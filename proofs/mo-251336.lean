import OMAStatements.S_mo_251336
open OMA.S_mo_251336

-- Prove the normal-equation case once (residual orthogonal to each v i, then Pythagoras via norm_add_sq_real) and reuse it for the other two parts.
theorem OMA.solution : type_of% @OMA.S_mo_251336.main := by
  intro I E _ _ _ _ v f G b
  refine (fun h => ⟨h, fun hu => h _ ?_, fun d hd hg => h _ ?_⟩) fun c hc a => ?_
  · have o (i) : inner ℝ (f - fit v c) (v i) = 0 := by
      simpa [fit, inner_sub_left, sum_inner, real_inner_smul_right, Matrix.mulVec, dotProduct, G, b, real_inner_comm, mul_comm, sub_eq_zero] using (congrFun hc i).symm
    simp [show f - fit v a = f - fit v c + ∑ i, (c i - a i) • v i by simp [fit, sub_smul], norm_add_sq_real, inner_sum, real_inner_smul_right, o]
  · simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]
  · ext; simp [Matrix.mulVec, dotProduct, hg, hd]
