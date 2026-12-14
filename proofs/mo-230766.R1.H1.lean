import OMAReductions.R_mo_230766_R1
import Mathlib

-- Step mo-230766.R1.H1: hypothesis H1 of reduction mo-230766.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : OMA.R_mo_230766_R1.H1 := by
  unfold OMA.R_mo_230766_R1.H1 OMA.S_mo_230766.Admits
  let u : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let v : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]
  let w : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let x : EuclideanSpace ℝ (Fin 3) := !₂[0, -1, 0]
  let y : EuclideanSpace ℝ (Fin 3) := !₂[-2 / 3, -1 / 3, 2 / 3]
  refine ⟨u, v, w, x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' constructor
    all_goals
      intro h
      try contradiction
    all_goals
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
      norm_num [u, v, w, x, y, PiLp.toLp_apply] at h0 <;> norm_num [u, v, w, x, y, PiLp.toLp_apply] at h1
  all_goals
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [u, v, w, x, y, PiLp.add_apply, PiLp.toLp_apply, Real.norm_eq_abs, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
