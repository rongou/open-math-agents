import OMAStatements.S_mo_332979
import Mathlib
open OMA.S_mo_332979
 theorem OMA.solution : type_of% @OMA.S_mo_332979.main := by
  have hs := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)
  have hp := Real.pi_pos
  refine ⟨2*Real.sqrt 2, by positivity, ?_, ?_, 1+Real.sqrt 2, 1-Real.sqrt 2, by ring, by ring, ?_⟩
  · intro p _
    have h : dot p ((planar (2*√2) p.1 p.2.1).1,(planar (2*√2) p.1 p.2.1).2,0) = 0 := by unfold dot planar; ring
    simp [compactField,h,planar]
    simp_all [V, dot, planar, compactField, sameAngle]
  · refine ⟨Real.pi / Real.sqrt 2, by positivity, fun θ => ⟨1, ?_⟩⟩
    push_cast
    field_simp
    <;> ring
  · rintro α β t ht ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hsum : ((m:ℝ)+n)*Real.pi=t := by linarith
    have hd : ((m:ℝ)+n) ≠ 0 := by intro h; rw [h,zero_mul] at hsum; linarith
    apply irrational_sqrt_two.ne_rational (m-n) (m+n)
    push_cast
    apply (eq_div_iff hd).2
    apply mul_right_cancel₀ (ne_of_gt hp)
    calc
      √2 * ((m:ℝ)+n) * Real.pi = √2*t := by rw [mul_assoc,hsum]
      _ = ((m:ℝ)-n)*Real.pi := by linarith
