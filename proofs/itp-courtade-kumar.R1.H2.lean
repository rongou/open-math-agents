import OMAReductions.R_itp_courtade_kumar_R1
import Mathlib

-- Adapted from the accepted entropy decomposition by @mattdorman.
open OMA.S_itp_courtade_kumar Real Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_itp_courtade_kumar_R1.H2 := by
  intro n p hp hp' f
  let j := jointProbability p f
  have hj : ∀ b y, 0 ≤ j b y := by
    intro b y
    unfold j jointProbability cubeAverage bitFlipKernel
    have hq : 0 ≤ 1 - p := by linarith
    exact div_nonneg (sum_nonneg fun x hx => by split <;> positivity) (by positivity)
  have term (b : Bool) (y : Cube n) :
      (if 0 < j b y then j b y * log (j b y / (functionMarginal p f b * observationMarginal p f y))
        else 0) =
      j b y * log (j b y) - j b y * log (functionMarginal p f b) -
        j b y * log (observationMarginal p f y) := by
    rcases (hj b y).eq_or_lt with e | h
    · simp [← e]
    · have hb : 0 < functionMarginal p f b :=
        h.trans_le (single_le_sum (fun y _ => hj b y) (mem_univ y))
      have hy : 0 < observationMarginal p f y :=
        h.trans_le (single_le_sum (fun b _ => hj b y) (mem_univ b))
      rw [if_pos h, log_div h.ne' (mul_pos hb hy).ne', log_mul hb.ne' hy.ne']
      ring
  unfold mutualInformation
  congr 1
  change (∑ b, ∑ y, if 0 < j b y then
    j b y * log (j b y / (functionMarginal p f b * observationMarginal p f y)) else 0) = _
  simp_rw [term, sum_sub_distrib, ← sum_mul, negMulLog, neg_mul, sum_neg_distrib]
  rw [Fintype.sum_prod_type]
  have h := sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Cube n)))
    (f := fun b y => j b y * log (observationMarginal p f y))
  simp_rw [← sum_mul] at h
  change _ = ∑ y, observationMarginal p f y * log (observationMarginal p f y) at h
  rw [h]
  unfold functionMarginal j
  ring
