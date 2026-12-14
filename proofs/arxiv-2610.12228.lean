import OMAStatements.S_arxiv_2610_12228
import Mathlib

open OMA.S_arxiv_2610_12228

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12228.main := by
  intro ε hp _
  dsimp only
  let c : ℝ := 1 / Real.sqrt 2
  let v := Real.sqrt (2*ε)
  let r : ℝ := Real.sqrt ε
  have hc : c^2 + c^2 = 1 := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hv : v*c = r := by
    dsimp [v,c,r]
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
  have hC : (c:ℂ)^2 + (c:ℂ)^2 = 1 := by exact_mod_cast hc
  have hV : (v:ℂ)*(c:ℂ) = (r:ℂ) := by exact_mod_cast hv
  have hm : lower (c:ℂ) c * upper 1 v * lower (c:ℂ) c =
      !![1, -(r:ℂ), (r:ℂ); (r:ℂ), 0, -1; (r:ℂ), 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,lower,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      first | linear_combination hC | linear_combination -hC | linear_combination hV | linear_combination -hV | ring
  refine ⟨by linarith, by simpa [v] using Real.sq_sqrt (by positivity : 0 ≤ 2*ε), hm, ?_⟩
  rintro ⟨u,v',c',s,σ,γ,h⟩
  rw [hm] at h
  have hu : u = 0 := by
    simpa [input,lower,Matrix.mul_apply,Fin.sum_univ_succ] using congrArg (star ∘ fun M : M => M 2 2) h
  have h22 := congrArg (fun M : M => M 1 1) h
  simp [input,lower,Matrix.mul_apply,Fin.sum_univ_succ,hu] at h22
  have hz : s = 0 := by aesop
  have h13 := congrArg (fun M : M => M 0 2) h
  simp [input,lower,Matrix.mul_apply,Fin.sum_univ_succ,hz,r] at h13
  exact (Real.sqrt_pos.2 hp).ne (by exact_mod_cast h13)
