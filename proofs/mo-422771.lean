import OMAStatements.S_mo_422771
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_422771.main := by
  constructor
  · intro Ω _ μ _ N hN W hi hg hv s
    have he (g : ℝ) : Var[(fun ω => ∑ j, (g * W j ω) * s j); μ] =
        g ^ 2 * ((∑ j, s j ^ 2) / (N : ℝ)) := by
      let X j ω := (g * s j) * W j ω
      have hx j : MemLp (X j) 2 μ := ((hg j).memLp (by norm_num)).const_mul _
      have hi' : iIndepFun X μ := hi.comp (fun j x => (g * s j) * x) (by fun_prop)
      have hsum : (fun ω => ∑ j, (g * W j ω) * s j) = ∑ j, X j := by
        ext ω; simp [X]; congr 1; ext j; ring
      rw [hsum, variance_sum hx]
      have hd i : ∑ j, cov[X i, X j; μ] = (g * s i) ^ 2 * (1 / (N : ℝ)) := by
        rw [Finset.sum_eq_single i (fun j _ hji => (hi'.indepFun hji.symm).covariance_eq_zero (hx i) (hx j))
          (by simp), covariance_self (hx i).aemeasurable]
        simp [X, variance_const_mul, hv]
      simp_rw [hd, mul_pow, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    refine ⟨he, fun a b ha hab ⟨j, hj⟩ => ?_⟩
    rw [he, he]
    exact mul_lt_mul_of_pos_right (by nlinarith)
      (div_pos (Finset.sum_pos' (fun k _ => sq_nonneg (s k)) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩)
        (by exact_mod_cast hN))
  · intro Ω _ μ _ N J g φ hφ
    exact ⟨0, fun _ _ => rfl, fun _ _ _ => by simp [hφ], fun _ _ => variance_zero μ⟩
