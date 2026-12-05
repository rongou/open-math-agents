import OMAStatements.S_arxiv_2503_00991
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_00991.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β u vx vy
    refine Prod.ext ?_ ?_ <;>
    simp only [OMA.S_arxiv_2503_00991.advect, OMA.S_arxiv_2503_00991.rotate,
      OMA.S_arxiv_2503_00991.perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub,
      Real.sin_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> ring
  · intro α β ux uy v
    refine Prod.ext ?_ ?_ <;>
    simp only [OMA.S_arxiv_2503_00991.divergence, OMA.S_arxiv_2503_00991.rotate,
      OMA.S_arxiv_2503_00991.perpendicular, Real.cos_add, Real.sin_add, Real.cos_sub,
      Real.sin_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> ring
  · intro α z d dp vz hd hdp
    have key : OMA.S_arxiv_2503_00991.verticalVelocity
        (fun t => Real.cos α * d t - Real.sin α * dp t) z =
        Real.cos α * OMA.S_arxiv_2503_00991.verticalVelocity d z -
          Real.sin α * OMA.S_arxiv_2503_00991.verticalVelocity dp z := by
      unfold OMA.S_arxiv_2503_00991.verticalVelocity
      rw [intervalIntegral.integral_sub (hd.const_mul _) (hdp.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [key]
    refine Prod.ext ?_ ?_ <;>
    simp only [OMA.S_arxiv_2503_00991.rotate,
      OMA.S_arxiv_2503_00991.perpendicular, Real.cos_neg, Real.sin_neg,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;> ring
