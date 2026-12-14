import OMAStatements.S_mo_324609
import Mathlib
open MeasureTheory Set
theorem OMA.solution : type_of% @OMA.S_mo_324609.main := by
 intro X inst h p a C c ha hC hc hheat hsub hi hg s x y hs
 let r : ℝ := s^2/4 + dist x y ^ 2/c
 have hr : 0 < r := by
  dsimp [r]
  positivity
 have hpoint (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
   u ^ (-(1/2 : ℝ)) * Real.exp (-(s^2/4*u)) * h (1/u) x y ≤
   C * (u ^ (a-1) * Real.exp (-(r*u))) := by
  have hu' : 0 < u := hu
  have hw : 0 ≤ u ^ (-(1/2 : ℝ)) * Real.exp (-(s^2/4*u)) := by positivity
  calc
   _ ≤ (u ^ (-(1/2 : ℝ)) * Real.exp (-(s^2/4*u))) *
     (C * u ^ (a-1/2) * Real.exp (-(dist x y ^ 2/c*u))) := mul_le_mul_of_nonneg_left (hheat u x y hu') hw
   _ = C * ((u ^ (-(1/2 : ℝ)) * u ^ (a-1/2)) *
     (Real.exp (-(s^2/4*u)) * Real.exp (-(dist x y ^ 2/c*u)))) := by ring
   _ = C * (u ^ (a-1) * Real.exp (-(r*u))) := by
     rw [← Real.rpow_add hu', ← Real.exp_add]
     congr 2
     · congr 1
       ring
     · congr 1
       rw [show r = s^2/4 + dist x y ^ 2/c from rfl]
       ring
 have hb := setIntegral_mono_on (hi s x y hs) ((hg r hr).const_mul C) measurableSet_Ioi hpoint
 rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr] at hb
 rw [hsub s x y hs]
 have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ s / (2 * Real.sqrt Real.pi) by positivity)
 dsimp [r] at hb'
 nlinarith [hb']

