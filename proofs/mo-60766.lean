import OMAStatements.S_mo_60766
import Mathlib
open OMA.S_mo_60766
private theorem v (a q y : ℝ) (b : 0 < a) (c : 0 < q) (d : 0 < y) : direction a q (0,y) = (0,1) := by
  let f := fun t => q * (-t) / Real.sqrt (t^2+y^2)^3
  have H := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  have m : (fun t => f (-t)) = fun t => -f t := by
    funext t
    simp [f] <;> ring
  rw [m, intervalIntegral.integral_neg, neg_neg] at H
  have l : (∫ t in -a..a, f t) = 0 := by linarith
  let g := fun t => q*y / Real.sqrt (t^2+y^2)^3
  have u (t) : 0 < g t := by dsimp [g]; positivity
  have e : 0 < ∫ t in -a..a, g t := by
    apply intervalIntegral.integral_pos (by linarith)
    · apply Continuous.continuousOn
      apply Continuous.div <;> first | fun_prop | intro t; exact ne_of_gt (by positivity)
    · exact fun t _ => (u t).le
    · exact ⟨0, ⟨by linarith, b.le⟩, u 0⟩
  have k : field a q (0,y) = (0,∫ t in -a..a, g t) := by
    apply Prod.ext
    · simpa [field, f] using l
    · simp [field, g]
  simp [direction,k,Real.sqrt_sq e.le, e.ne']
theorem OMA.solution : type_of% @OMA.S_mo_60766.main := by
  intro a q n o
  refine ⟨?_, ?_, ?_⟩
  · simp [outward,OMA.S_mo_60766.segment,n.le]
  · intro s p
    rw [show direction a q (outward s) = (0,1) from v a q s n o p]
    exact ⟨rfl,(hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_id s)⟩
  · intro y hy
    refine ⟨by simp [backward], by simp [backward,outward], ?_⟩
    intro s hs
    have h := sub_pos.mpr hs.2
    rw [show direction a q (backward y s) = (0,1) from v a q _ n o h]
    constructor
    · intro r
      have t : y - s = 0 := by simpa [backward,OMA.S_mo_60766.segment] using r.2
      linarith
    · change HasDerivAt (fun x => (0, y-x)) (-(0,1)) s
      simpa using (hasDerivAt_const s (0:ℝ)).prodMk ((hasDerivAt_const s y).sub (hasDerivAt_id s))
