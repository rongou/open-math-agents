import OMAStatements.S_mo_314057
import Mathlib
open OMA.S_mo_314057
private lemma expandL {n} (u v t : Fin n → ℝ) (s : ℝ × ℝ) : loss u v t s = s.1^2*dot u u + 2*s.1*s.2*dot u v + s.2^2*dot v v - 2*s.1*dot u t - 2*s.2*dot v t + dot t t := by
  unfold loss dot
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
private lemma vanish {n} (z : Fin n → ℝ) (h : (∑ i, (z i)^2) = 0) (i : Fin n) : z i = 0 := by
  have := Finset.single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith
theorem OMA.solution : type_of% @OMA.S_mo_314057.main := by
  intro n u v t s
  let a := dot u u
  let b := dot u v
  let c := dot v v
  let p := dot u t
  let q := dot v t
  let f := fit u v t
  have dz (w : Fin n → ℝ) : dot w (fun _ => 0) = 0 := by simp [dot]
  have hf : f = (if a*c-b^2 ≠ 0 then ((c*p-b*q)/(a*c-b^2),(a*q-b*p)/(a*c-b^2)) else if a ≠ 0 then (p/a,0) else if c ≠ 0 then (0,q/c) else (0,0)) := rfl
  have normal :  a*f.1+b*f.2=p ∧ b*f.1+c*f.2=q := by
    rw [hf]
    by_cases hd : a*c-b^2 ≠ 0
    · simp only [if_pos hd]
      constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd] <;> ring
    · have det : a*c-b^2 = 0 := not_ne_iff.mp hd
      by_cases ha : a ≠ 0
      · have hh := expandL u v (fun _ => 0) (-b,a)
        have hz : (∑ i, (-b*u i+a*v i)^2) = 0 := by
          simp only [loss, sub_zero, dz, mul_zero, add_zero] at hh
          change (∑ i, (-b*u i+a*v i)^2) = (-b)^2*a+2*(-b)*a*b+a^2*c at hh
          rw [hh]
          linear_combination a * det
        have eq : a*q=b*p := by
          dsimp [q,p,dot]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hi := vanish _ hz i

          linear_combination t i * hi
        simp only [if_neg hd, if_pos ha, mul_zero, add_zero]
        constructor <;> field_simp <;> nlinarith [eq]
      · have za : a = 0 := not_ne_iff.mp ha
        have zu (i) : u i = 0 := by
          apply vanish u _ i
          simpa [a,dot,pow_two] using za
        have zb : b = 0 := by simp [b,dot,zu]
        have zp : p = 0 := by simp [p,dot,zu]
        by_cases hc : c ≠ 0
        · simp only [if_neg hd, if_neg ha, if_pos hc]
          constructor <;> simp [za, zb, zp] <;> field_simp
        · have zv (i) : v i = 0 := by
            apply vanish v _ i
            simpa [c,dot,pow_two] using not_ne_iff.mp hc
          simp [f,fit,a,b,c,p,q,dot,zu,zv]
  have hpos : 0 ≤ loss u v (fun _ => 0) (s.1-f.1,s.2-f.2) := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [expandL] at hpos ⊢
  rw [expandL]
  simp only [dz, mul_zero, sub_zero, add_zero] at hpos
  rcases normal with ⟨h,k⟩
  change f.1^2*a+2*f.1*f.2*b+f.2^2*c-2*f.1*p-2*f.2*q+dot t t ≤ s.1^2*a+2*s.1*s.2*b+s.2^2*c-2*s.1*p-2*s.2*q+dot t t
  change 0 ≤ (s.1-f.1)^2*a+2*(s.1-f.1)*(s.2-f.2)*b+(s.2-f.2)^2*c at hpos
  rw [← h, ← k]
  linarith only [hpos]
