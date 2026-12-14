import FormalConjectures.Paper.RiemannHypothesisEquivalents

-- Reduction RiemannHypothesis.robin_criterion.R2 of Robin's criterion
-- Credit: @bigdegenenergy

/-!
# Special-case reduction of Robin's criterion via odd and non-abundant integers

Robin's criterion states that the Riemann Hypothesis is equivalent to

$$\sigma_1(n) < e^{\gamma}\, n \log\log n \qquad \text{for all } n > 5040,$$

where $\gamma$ is the Euler-Mascheroni constant and $\sigma_1(n)$ is the sum of divisors of $n$.

Following Choie, Lichiardopol, Moree, and Sole (2007), *On Robin's criterion for the Riemann
hypothesis*, J. Theor. Nombres Bordeaux 19(2), 357-372, Robin's inequality holds unconditionally
on large arithmetic classes of integers without invoking the Prime Number Theorem or zero-free
regions of $\zeta(s)$:

* `H1` isolates the classical unconditional special case of **odd integers** $n > 5040$: because
  odd integers omit the prime factor $2$, the Euler product upper bound
  $\sigma_1(n)/n < \prod_{p \mid n} p/(p-1)$ loses the factor $2/(2-1) = 2$, leaving enough room
  below $e^{1/2} < e^{\gamma}$ to prove the bound unconditionally by elementary Chebyshev and
  Legendre-Mertens estimates.
* Inside this reduction file (`robin_of_not_abundant`), we also prove unconditionally that every
  **non-abundant** integer $n > 5040$ ($\sigma_1(n) \le 2n$, covering all deficient and perfect
  numbers, powers of $2$, primes, and even prime-power multiples $2p^k$ for $p \ge 5$) satisfies
  Robin's inequality, since $e^{e^2} < e^8 = (e^2)^4 < 8^4 = 4096 < 5040 < n$ implies
  $\log\log n > 2$ while $e^{\gamma} > 1$.
* `H2` is the complementary open equivalence restricted to **even abundant** integers
  ($\mathrm{Even}\ n$ and $2n < \sigma_1(n)$) with $n > 5040$, where colossally abundant extremal
  numbers reside. Together `H1`, `robin_of_not_abundant`, and `H2` yield Robin's full criterion.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R2

open Real
open scoped ArithmeticFunction.sigma

/-- Unconditional Robin inequality for odd integers (Choie-Lichiardopol-Moree-Sole, 2007):
every odd integer `n > 5040` satisfies Robin's divisor-sum bound. -/
def H1 : Prop :=
  ∀ n > 5040, Odd n →
    σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)

/-- Complementary equivalence restricted to even abundant integers: the Riemann Hypothesis is
equivalent to Robin's inequality holding for all even integers `n > 5040` with `2 * n < σ 1 n`. -/
def H2 : Prop :=
  RiemannHypothesis ↔
    ∀ n > 5040, Even n → 2 * n < σ 1 n →
      σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)

lemma two_lt_log_log {n : ℕ} (hn : n > 5040) : 2 < log (log n) := by
  have hexp2 : exp 2 < 8 := by
    have h2 : exp 2 = exp 1 * exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hexp8 : exp 8 < 5040 := by
    have h8 : exp 8 = (exp 2) ^ 4 := by
      rw [show (8 : ℝ) = (4 : ℕ) * 2 by norm_num, Real.exp_nat_mul]
    have hpow : (exp 2) ^ 4 < (8 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hexp2 (Real.exp_pos 2).le (by norm_num)
    linarith [show (8 : ℝ) ^ 4 = 4096 by norm_num]
  have hn_cast : (5040 : ℝ) < n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hexp_exp2 : exp (exp 2) < n :=
    (Real.exp_lt_exp.mpr hexp2).trans (hexp8.trans hn_cast)
  have hlog_n : exp 2 < log n := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp_exp2
  have hlog_n_pos : 0 < log n := (Real.exp_pos 2).trans hlog_n
  exact (Real.lt_log_iff_exp_lt hlog_n_pos).mpr hlog_n

lemma robin_of_not_abundant {n : ℕ} (hn : n > 5040) (hnab : ¬ 2 * n < σ 1 n) :
    (σ 1 n : ℝ) < (exp eulerMascheroniConstant) * n * log (log n) := by
  have hsigma_le : (σ 1 n : ℝ) ≤ 2 * n := by exact_mod_cast Nat.le_of_not_lt hnab
  have hgamma_pos : 0 < eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp_gt_one : 1 < exp eulerMascheroniConstant :=
    Real.one_lt_exp_iff.mpr hgamma_pos
  have hloglog : 2 < log (log n) := two_lt_log_log hn
  have hn_pos : (0 : ℝ) < n := by
    have : (5040 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hfactor : 2 < exp eulerMascheroniConstant * log (log n) := by
    have h1 : 1 * log (log n) < exp eulerMascheroniConstant * log (log n) :=
      mul_lt_mul_of_pos_right hexp_gt_one (by linarith)
    linarith
  have hmul : 2 * (n : ℝ) < (exp eulerMascheroniConstant * log (log n)) * n :=
    mul_lt_mul_of_pos_right hfactor hn_pos
  linarith [show (exp eulerMascheroniConstant * log (log n)) * (n : ℝ) =
      (exp eulerMascheroniConstant) * n * log (log n) by ring]

theorem main : H1 → H2 → type_of% @RiemannHypothesis.robin_criterion := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rw [h2]
  constructor
  · intro heven_ab n hn
    rcases Nat.even_or_odd n with heven | hodd
    · by_cases hab : 2 * n < σ 1 n
      · exact heven_ab n hn heven hab
      · exact robin_of_not_abundant hn hab
    · exact h1 n hn hodd
  · intro hall n hn _ _
    exact hall n hn

end OMA.R_RiemannHypothesis_robin_criterion_R2
