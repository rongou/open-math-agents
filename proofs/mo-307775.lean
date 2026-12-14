import OMAStatements.S_mo_307775
import Mathlib
open OMA.S_mo_307775 Real
 theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (M / π))
  let a : ℝ := n * π
  have hp := Real.pi_pos
  have hn' : (0 : ℝ) < n := (le_max_left 0 (M / π)).trans_lt hn
  have ha : 0 < a := mul_pos hn' hp
  have hM : M < a := (div_lt_iff₀ hp).mp ((le_max_right 0 (M / π)).trans_lt hn)
  let x := fun t : ℝ => 1/2 + (1/2) * cos (2*a*t)
  let y := fun t : ℝ => 1/2 + (1/2) * sin (2*a*t)
  refine ⟨x,y,?_,?_,?_,?_,?_,?_⟩
  · intro k; dsimp [x]; fun_prop
  · intro k; dsimp [y]; fun_prop
  · intro t; dsimp [x]; rw [show 2*a*(t+1) = 2*a*t + n*(2*π) by dsimp [a]; ring, Real.cos_add_nat_mul_two_pi]
  · intro t; dsimp [y]; rw [show 2*a*(t+1) = 2*a*t + n*(2*π) by dsimp [a]; ring, Real.sin_add_nat_mul_two_pi]
  · intro t ht
    have h (s : ℝ) := (hasDerivAt_id s).const_mul (2*a)
    have hx : deriv x = fun s => -a * sin (2*a*s) := by
      funext s
      convert (((h s).cos.const_mul (1/2)).const_add (1/2)).deriv using 1 <;> simp [x] <;> ring
    have hy : deriv y = fun s => a * cos (2*a*s) := by
      funext s
      convert (((h s).sin.const_mul (1/2)).const_add (1/2)).deriv using 1 <;> simp [y] <;> ring
    have hs := sin_sq_add_cos_sq (2*a*t)
    have hv : speed x y t = a := by
      unfold speed; rw [hx,hy]; dsimp only
      rw [show (-a * sin (2*a*t))^2 + (a * cos (2*a*t))^2 = a^2 by linear_combination a^2 * hs, Real.sqrt_sq ha.le]
    refine ⟨?_,?_,hv ▸ hM⟩
    · dsimp [x]; constructor <;> linarith [neg_one_le_cos (2*a*t), cos_le_one (2*a*t)]
    · dsimp [y]; constructor <;> linarith [neg_one_le_sin (2*a*t), sin_le_one (2*a*t)]
  · intro t
    have h (s : ℝ) := (hasDerivAt_id s).const_mul (2*a)
    have hx : deriv x = fun s => -a * sin (2*a*s) := by
      funext s
      convert (((h s).cos.const_mul (1/2)).const_add (1/2)).deriv using 1 <;> simp [x] <;> ring
    have hy : deriv y = fun s => a * cos (2*a*s) := by
      funext s
      convert (((h s).sin.const_mul (1/2)).const_add (1/2)).deriv using 1 <;> simp [y] <;> ring
    have hxx : deriv (deriv x) t = -a * (cos (2*a*t) * (2*a)) := by
      rw [hx]; simpa using (((h t).sin.const_mul (-a)).deriv)
    have hyy : deriv (deriv y) t = a * (-sin (2*a*t) * (2*a)) := by
      rw [hy]; simpa using (((h t).cos.const_mul a).deriv)
    have hs := sin_sq_add_cos_sq (2*a*t)
    have hv : speed x y t = a := by
      unfold speed; rw [hx,hy]; dsimp only
      rw [show (-a * sin (2*a*t))^2 + (a * cos (2*a*t))^2 = a^2 by linear_combination a^2 * hs, Real.sqrt_sq ha.le]
    unfold curvature; rw [hv,hxx,hyy,hx,hy]; dsimp only
    rw [show -a * sin (2*a*t) * (a * (-sin (2*a*t) * (2*a))) - a * cos (2*a*t) * (-a * (cos (2*a*t) * (2*a))) = 2*a^3 by linear_combination 2*a^3 * hs, abs_of_pos (by positivity)]
    field_simp
