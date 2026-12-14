import OMAStatements.S_mo_73157
import Mathlib
open OMA.S_mo_73157 Real Set
theorem OMA.solution : type_of% @OMA.S_mo_73157.main := by
  intro A h
  have hs := sq_sqrt (show 0 ≤ A / 2 by linarith)
  have hn := sqrt_nonneg (A / 2)
  have hw : 1 < 2 * sqrt (A/2) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hp
      rcases sq_eq_one_iff.mp hp with rfl | rfl
      · simp
      · simp
    · rintro (rfl|rfl) <;> norm_num
  · constructor <;> unfold width <;> convert hw using 2 <;> norm_num
  · simp [energy]; linarith
  · intro q p ho
    let f := fun t => energy A t (q t) (p t)
    have hd (t : ℝ) : HasDerivAt f 0 t := by
      obtain ⟨hq,hp⟩ := ho t
      have hh := (((hp.pow 3).div_const 3).sub hp).add (((hq.sub (hasDerivAt_id t)).cos).const_mul A)
      change HasDerivAt f _ t at hh
      convert hh using 1
      change (0:ℝ) = (3 * p t ^ (3-1:ℕ) * (A * sin (q t-t)) / 3 - A * sin (q t-t)) + A * (-sin (q t-t) * (p t^2-1))
      ring
    have hc (t : ℝ) : f t = f 0 := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
    refine ⟨hc, ?_⟩
    have hp (k : ℕ) : energy A 0 (q (k*(2*Real.pi))) (p (k*(2*Real.pi))) = f 0 := by
      rw [← hc (k*(2*Real.pi))]; simp [f, energy, cos_sub_nat_mul_two_pi]
    rintro ⟨n,m,hn,hm⟩
    rw [hp] at hn hm
    linarith

