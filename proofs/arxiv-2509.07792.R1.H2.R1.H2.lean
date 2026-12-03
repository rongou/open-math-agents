import OMAReductions.R_arxiv_2509_07792_R1_H2_R1
import Mathlib

open Complex LSeries

/-- On the line `re s = 2`, an L-series absolutely convergent at `2` is bounded by the sum of
the absolute values of its terms at `2`. -/
lemma norm_LSeries_le_on_line {f : ℕ → ℂ} (hf : LSeriesSummable f 2) (y : ℝ) :
    ‖LSeries f (2 + y * I)‖ ≤ ∑' n, ‖term f 2 n‖ := by
  have hre : (2 + y * I : ℂ).re = (2 : ℂ).re := by simp
  have heq : ∀ n, ‖term f (2 + y * I) n‖ = ‖term f 2 n‖ := by
    intro n; simp only [norm_term_eq, hre]
  have hs : Summable fun n => ‖term f (2 + y * I) n‖ := by
    simp_rw [heq]; exact hf.norm
  calc ‖LSeries f (2 + y * I)‖ = ‖∑' n, term f (2 + y * I) n‖ := rfl
    _ ≤ ∑' n, ‖term f (2 + y * I) n‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' n, ‖term f 2 n‖ := by simp_rw [heq]

lemma summable_logPow (n : ℕ) : LSeriesSummable (logMul^[n] 1) 2 := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [absicssaOfAbsConv_logPowMul, abscissaOfAbsConv_one]
  norm_num
  exact_mod_cast (by norm_num : (1:ℝ) < 2)

lemma iterate_deriv_eventuallyEq {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    deriv^[n] riemannZeta =ᶠ[nhds s] deriv^[n] (LSeries 1) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id]
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  | succ n ih =>
    simp only [Function.iterate_succ']
    exact ih.deriv

lemma iteratedDeriv_zeta_eq {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    iteratedDeriv n riemannZeta s = (-1) ^ n * LSeries (logMul^[n] 1) s := by
  rw [iteratedDeriv_eq_iterate, (iterate_deriv_eventuallyEq hs n).eq_of_nhds,
    ← iteratedDeriv_eq_iterate, LSeries_iteratedDeriv]
  rw [abscissaOfAbsConv_one]; exact_mod_cast hs

lemma logDeriv_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta s = - LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]
  ring

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1.H2 := by
  intro n
  refine ⟨(∑' k, ‖term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 k‖) *
    ∑' k, ‖term (logMul^[n] 1) 2 k‖, fun y => ?_⟩
  have hs : 1 < (2 + y * I : ℂ).re := by simp
  rw [logDeriv_zeta_eq hs, iteratedDeriv_zeta_eq hs, norm_mul, norm_neg, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul
    (norm_LSeries_le_on_line (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp)) y)
    (norm_LSeries_le_on_line (summable_logPow n) y) (norm_nonneg _)
    (tsum_nonneg fun _ => norm_nonneg _)
