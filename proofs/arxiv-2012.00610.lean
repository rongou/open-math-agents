import OMAStatements.S_arxiv_2012_00610

-- Problem arxiv-2012.00610: for every eps > 0 and all sufficiently large real x,
-- (log 2 - eps) x / log x <= pi(x) <= (2 log 2 + eps) x / log x.
-- Upstream: statements/arxiv-2012.00610.lean (declaration OMA.S_arxiv_2012_00610.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. Upper bound: Chebyshev's bound pi(x) <= (log 4 + eps) x / log x for large x (Mathlib:
-- Chebyshev.eventually_primeCounting_le), and log 4 = 2 log 2.
-- Lower bound: pi(x) >= ((x - 1) log 2 - log (x + 2)) / log x for x > 1 (Mathlib: Chebyshev.pi_ge'). For
-- x >= 2 we have log (x + 2) <= log 2 + log x, and for large x, log x <= (eps / 2) x and 4 log 2 <= eps x, so
-- (x - 1) log 2 - log (x + 2) >= (log 2 - eps) x.

open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_00610.main := by
  intro ε hε
  have hup := Chebyshev.eventually_primeCounting_le hε
  have hlog := Real.isLittleO_log_id_atTop.bound (half_pos hε)
  filter_upwards [hup, hlog, eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (4 * Real.log 2 / ε)]
    with x h1 h2 h3 h4
  have hx1 : (1 : ℝ) < x := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx1
  constructor
  · refine le_trans ?_ (Chebyshev.pi_ge' hx1)
    rw [← mul_div_assoc]
    have h5 : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      exact Real.log_le_log (by linarith) (by linarith)
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hlogpos.le, abs_of_nonneg hx0] at h2
    rw [div_le_iff₀ hε] at h4
    exact div_le_div_of_nonneg_right (by linarith) hlogpos.le
  · have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rwa [e, mul_div_assoc] at h1
