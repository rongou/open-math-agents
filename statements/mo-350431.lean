import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OMA.S_mo_350431

/--
In MathOverflow question 350431 ("Second moment estimates for $\zeta(s)$: different methods?"),
the asker and answer discuss explicit second-moment formulas for $\zeta(\sigma + i t)$
(including Titchmarsh Theorem 7.2, $\int_0^T |\zeta(\sigma + it)|^2\,dt \sim \zeta(2\sigma)\,T$).

We formalize the explicit Dirichlet-polynomial mean-value theorem at the heart of the
second moment calculation: for any $N \in \mathbb{N}$ and $\sigma \in \mathbb{R}$,
1. (Explicit error bound for all $T > 0$):
   $$\left|\int_0^T \left\|\sum_{n=1}^N (n : \mathbb{C})^{-\sigma - it}\right\|^2 dt
     - T \sum_{n=1}^N n^{-2\sigma}\right|
     \le 2 \sum_{m=1}^N \sum_{\substack{n=1 \\ n \ne m}}^N
         \frac{(m : \mathbb{R})^{-\sigma} (n : \mathbb{R})^{-\sigma}}{|\log(n / m)|}.$$
2. (Mean-square asymptotic):
   $$\lim_{T \to +\infty} \frac{1}{T}
     \int_0^T \left\|\sum_{n=1}^N (n : \mathbb{C})^{-\sigma - it}\right\|^2 dt
     = \sum_{n=1}^N n^{-2\sigma}.$$

Credit: @yhay81
-/
theorem main :
    ∀ (N : ℕ) (σ : ℝ),
      (∀ T : ℝ, 0 < T →
        |(∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2) -
          T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 * σ))| ≤
        2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (· ≠ m),
          ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) / |Real.log ((n : ℝ) / (m : ℝ))|) ∧
      Filter.Tendsto
        (fun T : ℝ => (1 / T) *
          ∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ) - Complex.I * (t : ℂ))‖ ^ 2)
        Filter.atTop (nhds (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(2 * σ)))) := by
  sorry

end OMA.S_mo_350431
