import OMAStatements.S_arxiv_2605_30499

-- Problem: Exact asymptotics of the ruin probability in the Sparre Andersen model
-- Upstream: formal-conjectures statements/arxiv-2605.30499.lean:0 (declaration OMA.S_arxiv_2605_30499.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- With X = -V the integrand is |X| * exp (β * X): Mathlib's moment bound at an interior point of
-- integrableExpSet, with exponent 1, after rewriting exp X ^ β = exp (X * β) and log (exp X) = X.

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  have h := ProbabilityTheory.integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hβ 1
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [pow_one, Real.log_exp]
  rw [← Real.exp_mul, mul_comm (-V ω) β, mul_comm]
