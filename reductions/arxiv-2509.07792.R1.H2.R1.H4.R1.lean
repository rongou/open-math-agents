import OMAReductions.R_arxiv_2509_07792_R1_H2_R1

namespace OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1

open Complex Filter Asymptotics Topology MeasureTheory

def H1 : Prop :=
  ∀ (b : ℕ → ℂ) (C : ℝ) (k m : ℕ), (∀ n : ℕ, ‖b n‖ ≤ C * (1 + Real.log n) ^ k) →
    (fun T : ℝ => (∫ t : ℝ in (2 : ℝ)..T, LSeries b (5 / 4 - t * I) *
        (2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
          cos (Real.pi * (5 / 4 - t * I) / 2)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) /
        (2 * Real.pi) -
      ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b n * (Real.log n : ℂ) ^ m) =O[atTop]
      (fun T : ℝ => T ^ (3 / 4 : ℝ) * Real.log T ^ m)

def H2 : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
    ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
      cos (Real.pi * (5 / 4 - t * I) / 2)‖ ≤ C * t ^ (3 / 4 : ℝ)

def H3 : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
    ‖iteratedDeriv j (fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
        (5 / 4 - t * I) -
      2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
        cos (Real.pi * (5 / 4 - t * I) / 2) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
      C * ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
        cos (Real.pi * (5 / 4 - t * I) / 2)‖ * (1 + Real.log t) ^ j / t

def H4 : Prop :=
  ∀ n : ℕ, (fun X : ℝ => ∑ N ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ N.divisors,
      ArithmeticFunction.vonMangoldt d * Real.log d ^ n) ~[atTop]
    (fun X : ℝ => X * Real.log X ^ (n + 1) / (n + 1))

theorem logMul_iter_one (k n : ℕ) :
    (LSeries.logMul^[k] 1) n = ((Real.log n ^ k : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih, ← Complex.natCast_log]
    push_cast
    ring

theorem ereal_lt {s : ℂ} (h : 1 < s.re) : (1 : EReal) < (s.re : EReal) := by
  exact_mod_cast h

theorem absc_logPow (k : ℕ) : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] 1) ≤ 1 := by
  rw [LSeries.absicssaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]

theorem absc_vonMangoldt :
    LSeries.abscissaOfAbsConv (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)

theorem absc_conv (k : ℕ) : LSeries.abscissaOfAbsConv (LSeries.convolution
    (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (LSeries.logMul^[k] 1)) ≤ 1 :=
  (LSeries.abscissaOfAbsConv_convolution_le _ _).trans (max_le absc_vonMangoldt (absc_logPow k))

theorem summable_of_absc {b : ℕ → ℂ} (hb : LSeries.abscissaOfAbsConv b ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable b s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_of_le_of_lt hb (ereal_lt hs))

theorem lseries_bound {b : ℕ → ℂ} (hb : LSeries.abscissaOfAbsConv b ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖LSeries b (5 / 4 - t * I)‖ ≤ B := by
  have hs : LSeriesSummable b (5 / 4 : ℂ) := summable_of_absc hb (by norm_num)
  have hsn : Summable fun n => ‖LSeries.term b (5 / 4 : ℂ) n‖ := summable_norm_iff.mpr hs
  refine ⟨∑' n, ‖LSeries.term b (5 / 4 : ℂ) n‖, tsum_nonneg fun _ => norm_nonneg _, fun t => ?_⟩
  have he : ∀ n, ‖LSeries.term b (5 / 4 - t * I) n‖ = ‖LSeries.term b (5 / 4 : ℂ) n‖ := by
    intro n
    simp only [LSeries.norm_term_eq]
    norm_num
  have hsn' : Summable fun n => ‖LSeries.term b (5 / 4 - t * I) n‖ := by
    simp only [he]
    exact hsn
  calc ‖LSeries b (5 / 4 - t * I)‖ = ‖∑' n, LSeries.term b (5 / 4 - t * I) n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term b (5 / 4 - t * I) n‖ := norm_tsum_le_tsum_norm hsn'
    _ = ∑' n, ‖LSeries.term b (5 / 4 : ℂ) n‖ := by simp only [he]

theorem lseries_contAt {b : ℕ → ℂ} (hb : LSeries.abscissaOfAbsConv b ≤ 1) (t : ℝ) :
    ContinuousAt (fun t : ℝ => LSeries b (5 / 4 - t * I)) t := by
  have hre : LSeries.abscissaOfAbsConv b < ((5 / 4 - t * I : ℂ).re : EReal) :=
    lt_of_le_of_lt hb (ereal_lt (by simp; norm_num))
  exact ((LSeries_analyticOnNhd b) (5 / 4 - t * I) hre).continuousAt.comp
    (f := fun t : ℝ => (5 / 4 - t * I : ℂ)) (by fun_prop)

theorem G_fe (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    {u : ℂ} (hu : 1 < u.re) : riemannZeta (1 - u) = G u * riemannZeta u := by
  have hn : ∀ n : ℕ, u ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 : u ≠ 1 := by
    intro h
    rw [h] at hu
    simp at hu
  rw [riemannZeta_one_sub hn h1, hG]

theorem G_diff (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2)) :
    DifferentiableOn ℂ G {u : ℂ | 0 < u.re} := by
  intro u hu
  have hu' : 0 < u.re := hu
  have hn : ∀ m : ℕ, u ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hG]
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w)) u :=
    (differentiableAt_id.neg).const_cpow (Or.inl hpi)
  have h2 : DifferentiableAt ℂ Gamma u := differentiableAt_Gamma u hn
  have h3 : DifferentiableAt ℂ (fun w : ℂ => cos (Real.pi * w / 2)) u := by fun_prop
  exact ((h1.const_mul 2).mul h2).mul h3

theorem G_contDiffAt (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    {u : ℂ} (hu : 0 < u.re) (m : ℕ) : ContDiffAt ℂ m G u :=
  ((G_diff G hG).analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hu)).contDiffAt

theorem zeta_iter_left (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    {w : ℂ} (hw : 1 < w.re) (m : ℕ) :
    iteratedDeriv m riemannZeta (1 - w) = (-1) ^ m * ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℂ) * iteratedDeriv i G w * iteratedDeriv (m - i) riemannZeta w := by
  have hev : riemannZeta =ᶠ[𝓝 (1 - w)] fun z => (G * riemannZeta) (1 - z) := by
    have hmem : {z : ℂ | z.re < 0} ∈ 𝓝 (1 - w) :=
      (isOpen_lt continuous_re continuous_const).mem_nhds (by simp; linarith)
    filter_upwards [hmem] with z hz
    have hz' : z.re < 0 := hz
    have h1 : 1 < (1 - z).re := by simp; linarith
    have := G_fe G hG h1
    rw [sub_sub_cancel] at this
    rw [this]
    rfl
  have hζ : ContDiffAt ℂ m riemannZeta w := by
    have hw1 : w ∈ ({1}ᶜ : Set ℂ) := by
      intro h
      rw [Set.mem_singleton_iff] at h
      rw [h] at hw
      simp at hw
    exact (analyticOn_riemannZeta w hw1).contDiffAt
  rw [hev.iteratedDeriv_eq m, iteratedDeriv_comp_const_sub m (G * riemannZeta) 1]
  simp only [sub_sub_cancel, smul_eq_mul]
  rw [iteratedDeriv_mul (G_contDiffAt G hG (by linarith) m) hζ]

theorem zeta_iter_right {w : ℂ} (hw : 1 < w.re) (k : ℕ) :
    iteratedDeriv k riemannZeta w = (-1) ^ k * LSeries (LSeries.logMul^[k] 1) w := by
  have hev : riemannZeta =ᶠ[𝓝 w] LSeries 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  rw [hev.iteratedDeriv_eq k, LSeries_iteratedDeriv k
    (by rw [LSeries.abscissaOfAbsConv_one]; exact ereal_lt hw)]

theorem logDeriv_left (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    {w : ℂ} (hw : 1 < w.re) (hG0 : G w ≠ 0) :
    logDeriv riemannZeta (1 - w) =
      -(deriv G w / G w) + LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) w := by
  have hz : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
  rw [logDeriv_apply, ← iteratedDeriv_one, zeta_iter_left G hG hw 1, G_fe G hG hw,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.sub_self]
  field_simp
  ring

theorem integrand_eq (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    logDeriv riemannZeta (-1 / 4 + t * I) * iteratedDeriv n riemannZeta (-1 / 4 + t * I) =
      (-(deriv G (5 / 4 - t * I) / G (5 / 4 - t * I)) +
        LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 - t * I)) *
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (-1) ^ j *
        iteratedDeriv j G (5 / 4 - t * I) * LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I) := by
  have hw : 1 < (5 / 4 - t * I : ℂ).re := by simp; norm_num
  have e : (-1 / 4 + t * I : ℂ) = 1 - (5 / 4 - t * I) := by ring
  have hG0 : G (5 / 4 - t * I) ≠ 0 := by
    intro h0
    have h := G_fe G hG hw
    rw [h0, zero_mul, ← e] at h
    exact OMA.R_arxiv_2509_07792_R1_H2_R1.zeta_left_ne_zero ht h
  rw [e, logDeriv_left G hG hw hG0, zeta_iter_left G hG hw n]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [zeta_iter_right hw (n - j)]
  have hp : ((-1 : ℂ)) ^ n = (-1) ^ j * (-1) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  have hsq : ((-1 : ℂ)) ^ (n - j) * (-1) ^ (n - j) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hp]
  linear_combination ((n.choose j : ℂ) * (-1) ^ j * iteratedDeriv j G (5 / 4 - t * I) *
    LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I)) * hsq

theorem G_ne_zero (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    {t : ℝ} (ht : 0 < t) : G (5 / 4 - t * I) ≠ 0 := by
  have hw : 1 < (5 / 4 - t * I : ℂ).re := by simp; norm_num
  have e : (-1 / 4 + t * I : ℂ) = 1 - (5 / 4 - t * I) := by ring
  intro h0
  have h := G_fe G hG hw
  rw [h0, zero_mul, ← e] at h
  exact OMA.R_arxiv_2509_07792_R1_H2_R1.zeta_left_ne_zero ht h

theorem collapse_real (n : ℕ) (hn : 1 ≤ n) (N : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * (-1) ^ j) *
      ((∑ p ∈ N.divisorsAntidiagonal,
          ArithmeticFunction.vonMangoldt p.1 * Real.log p.2 ^ (n - j)) * Real.log N ^ j -
        Real.log N ^ (n - j) * Real.log N ^ (j + 1)) =
      (-1) ^ n * ∑ d ∈ N.divisors, ArithmeticFunction.vonMangoldt d * Real.log d ^ n := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * (-1) ^ j) *
      (Real.log N ^ (n - j) * Real.log N ^ (j + 1)) = 0 := by
    have e : ∀ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * (-1) ^ j) *
        (Real.log N ^ (n - j) * Real.log N ^ (j + 1)) =
        Real.log N ^ (n + 1) * ((-1) ^ j * 1 ^ (n - j) * (n.choose j : ℝ)) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← pow_add, show n - j + (j + 1) = n + 1 by omega]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← add_pow]
    simp [zero_pow (show n ≠ 0 by omega)]
  rw [h2, sub_zero]
  have e1 : ∀ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * (-1) ^ j) *
      ((∑ p ∈ N.divisorsAntidiagonal,
          ArithmeticFunction.vonMangoldt p.1 * Real.log p.2 ^ (n - j)) * Real.log N ^ j) =
      ∑ p ∈ N.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 *
        ((-Real.log N) ^ j * Real.log p.2 ^ (n - j) * (n.choose j : ℝ)) := by
    intro j _
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [neg_pow]
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← add_pow]
  have e2 : ∀ p ∈ N.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 *
      (-Real.log N + Real.log p.2) ^ n =
      (-1) ^ n * (ArithmeticFunction.vonMangoldt p.1 * Real.log p.1 ^ n) := by
    intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨hmul, hN0⟩ := hp
    have h1 : p.1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hmul
      exact hN0 hmul.symm
    have h2 : p.2 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact hN0 hmul.symm
    have hl : Real.log N = Real.log p.1 + Real.log p.2 := by
      rw [← hmul, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr h1) (Nat.cast_ne_zero.mpr h2)]
    rw [hl, show -(Real.log p.1 + Real.log p.2) + Real.log p.2 = -Real.log p.1 by ring, neg_pow]
    ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum,
    Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.vonMangoldt a * Real.log a ^ n)]

theorem conv_apply (k N : ℕ) :
    LSeries.convolution (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (LSeries.logMul^[k] 1) N =
      ((∑ p ∈ N.divisorsAntidiagonal,
        ArithmeticFunction.vonMangoldt p.1 * Real.log p.2 ^ k : ℝ) : ℂ) := by
  rw [LSeries.convolution_def]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [logMul_iter_one]
  push_cast
  ring

theorem conv_real_bound (k N : ℕ) :
    ∑ p ∈ N.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 * Real.log p.2 ^ k ≤
      Real.log N ^ (k + 1) := by
  have hle : ∀ p ∈ N.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 * Real.log p.2 ^ k ≤
      ArithmeticFunction.vonMangoldt p.1 * Real.log N ^ k := by
    intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨hmul, hN0⟩ := hp
    have h2 : p.2 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      exact hN0 hmul.symm
    have h1 : p.1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hmul
      exact hN0 hmul.symm
    have hp2 : p.2 ≤ N := by
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
    have hl0 : 0 ≤ Real.log p.2 := Real.log_natCast_nonneg _
    have hl : Real.log p.2 ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h2) (by exact_mod_cast hp2)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl k)
      ArithmeticFunction.vonMangoldt_nonneg
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (fun a _ => ArithmeticFunction.vonMangoldt a),
    ArithmeticFunction.vonMangoldt_sum]
  ring

theorem conv_real_nonneg (k N : ℕ) :
    0 ≤ ∑ p ∈ N.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 * Real.log p.2 ^ k :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem logPow_hyp (k : ℕ) :
    ∀ n : ℕ, ‖(LSeries.logMul^[k] 1) n‖ ≤ 1 * (1 + Real.log n) ^ k := by
  intro n
  rw [logMul_iter_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _), one_mul]
  exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) (by linarith) k

theorem conv_hyp (k : ℕ) :
    ∀ n : ℕ, ‖LSeries.convolution (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      (LSeries.logMul^[k] 1) n‖ ≤ 1 * (1 + Real.log n) ^ (k + 1) := by
  intro n
  rw [conv_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (conv_real_nonneg k n),
    one_mul]
  exact (conv_real_bound k n).trans
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (by linarith) _)

theorem isEquivalent_ofReal {u v : ℝ → ℝ} (h : u ~[atTop] v) :
    (fun T => (u T : ℂ)) ~[atTop] (fun T => (v T : ℂ)) := by
  rw [IsEquivalent] at h ⊢
  rw [← isLittleO_norm_norm] at h ⊢
  have e1 : (fun x => ‖((fun T => (u T : ℂ)) - (fun T => (v T : ℂ))) x‖) =
      fun x => ‖(u - v) x‖ := by
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
  have e2 : (fun x => ‖(v x : ℂ)‖) = fun x => ‖v x‖ := by
    funext x
    rw [Complex.norm_real]
  rw [e1, e2]
  exact h

theorem id_isLittleO_main (n : ℕ) : (fun T : ℝ => T) =o[atTop]
    (fun T : ℝ => (((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
      Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ)) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [OMA.R_arxiv_2509_07792_R1_H2_R1.self_le_main n hc, eventually_ge_atTop 0]
    with T h hT0
  rw [Real.norm_eq_abs, abs_of_nonneg hT0]
  exact h

theorem E_isLittleO (n : ℕ) :
    (fun T : ℝ => T ^ (3 / 4 : ℝ) * Real.log T ^ (n + 1)) =o[atTop] (fun T : ℝ => T) := by
  have h := isLittleO_log_rpow_rpow_atTop ((n + 1 : ℕ) : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)
  simp only [Real.rpow_natCast] at h
  have h2 := (isBigO_refl (fun T : ℝ => T ^ (3 / 4 : ℝ)) atTop).mul_isLittleO h
  refine h2.congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [← Real.rpow_add hT]
  norm_num

theorem bigO_pow_mono {m N : ℕ} (hm : m ≤ N) :
    (fun T : ℝ => T ^ (3 / 4 : ℝ) * Real.log T ^ m) =O[atTop]
      (fun T : ℝ => T ^ (3 / 4 : ℝ) * Real.log T ^ N) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  rw [norm_mul, norm_mul, norm_pow, norm_pow, one_mul, Real.norm_eq_abs (Real.log T),
    abs_of_nonneg (by linarith)]
  gcongr

theorem decomp (n : ℕ) (Gw DΛ L : ℂ) (der D Dc : ℕ → ℂ) (hG0 : Gw ≠ 0)
    (hDc : ∀ k, Dc k = DΛ * D k) :
    (-(der 1 / Gw) + DΛ) * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * (-1) ^ j * der j *
        D (n - j) -
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * (-1) ^ j) *
        (Dc (n - j) * Gw * L ^ j - D (n - j) * Gw * L ^ (j + 1)) =
    ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * (-1) ^ j) * Gw * D (n - j) *
      ((-(der 1 / Gw) + DΛ) * (der j / Gw) - (-L + DΛ) * L ^ j) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hDc]
  field_simp
  ring

theorem term_bound {P1 Pj L DΛ : ℂ} {ℓ x Cs BΛ : ℝ} (j n : ℕ) (hj : j ≤ n) (hℓ : 1 ≤ ℓ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hCs : 0 ≤ Cs) (hBΛ0 : 0 ≤ BΛ) (hL : ‖L‖ ≤ ℓ)
    (hP1 : ‖P1 - L‖ ≤ Cs * ℓ * x) (hPj : ‖Pj - L ^ j‖ ≤ Cs * ℓ ^ j * x) (hD : ‖DΛ‖ ≤ BΛ) :
    ‖(-P1 + DΛ) * Pj - (-L + DΛ) * L ^ j‖ ≤ (Cs * (1 + Cs) + (BΛ + 1) * Cs) * ℓ ^ (n + 1) * x := by
  have e : (-P1 + DΛ) * Pj - (-L + DΛ) * L ^ j = -((P1 - L) * Pj) + (DΛ - L) * (Pj - L ^ j) := by
    ring
  have ha1 : 1 ≤ ℓ ^ j := one_le_pow₀ hℓ
  have hac : ℓ * ℓ ^ j ≤ ℓ ^ (n + 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hℓ (by omega)
  have hac' : ℓ ^ j ≤ ℓ ^ (n + 1) := pow_le_pow_right₀ hℓ (by omega)
  have hPn : ‖Pj‖ ≤ ℓ ^ j + Cs * ℓ ^ j * x := by
    calc ‖Pj‖ = ‖L ^ j + (Pj - L ^ j)‖ := by ring_nf
      _ ≤ ‖L ^ j‖ + ‖Pj - L ^ j‖ := norm_add_le _ _
      _ ≤ ℓ ^ j + Cs * ℓ ^ j * x := by
        gcongr
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hL j
  have hDL : ‖DΛ - L‖ ≤ BΛ + ℓ := (norm_sub_le _ _).trans (add_le_add hD hL)
  rw [e]
  have hstep : ‖-((P1 - L) * Pj) + (DΛ - L) * (Pj - L ^ j)‖ ≤
      Cs * ℓ * x * (ℓ ^ j + Cs * ℓ ^ j * x) + (BΛ + ℓ) * (Cs * ℓ ^ j * x) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul]
    exact add_le_add (mul_le_mul hP1 hPn (norm_nonneg _) (by positivity))
      (mul_le_mul hDL hPj (norm_nonneg _) (by positivity))
  refine hstep.trans ?_
  have hxx : x * x ≤ x := by nlinarith
  have h1 : Cs * (ℓ * ℓ ^ j) * x ≤ Cs * ℓ ^ (n + 1) * x := by
    have := mul_le_mul_of_nonneg_left hac hCs
    nlinarith
  have h2 : Cs ^ 2 * (ℓ * ℓ ^ j) * (x * x) ≤ Cs ^ 2 * ℓ ^ (n + 1) * x := by
    have hq : 0 ≤ Cs ^ 2 * (ℓ * ℓ ^ j) := by positivity
    have := mul_le_mul_of_nonneg_left hxx hq
    have h3 := mul_le_mul_of_nonneg_left hac (sq_nonneg Cs)
    nlinarith
  have h3 : BΛ * Cs * ℓ ^ j * x ≤ BΛ * Cs * ℓ ^ (n + 1) * x := by
    have := mul_le_mul_of_nonneg_left hac' (mul_nonneg hBΛ0 hCs)
    nlinarith
  nlinarith

theorem ratio_bound {der Gw L : ℂ} {c ℓ t : ℝ} (j : ℕ) (hG0 : Gw ≠ 0) (ht : 0 < t)
    (h : ‖der - Gw * L ^ j‖ ≤ c * ‖Gw‖ * ℓ ^ j / t) (hℓ : 0 ≤ ℓ) :
    ‖der / Gw - L ^ j‖ ≤ |c| * ℓ ^ j * (1 / t) := by
  have hGn : 0 < ‖Gw‖ := norm_pos_iff.mpr hG0
  have e : der / Gw - L ^ j = (der - Gw * L ^ j) / Gw := by field_simp
  rw [e, norm_div, div_le_iff₀ hGn]
  calc ‖der - Gw * L ^ j‖ ≤ c * ‖Gw‖ * ℓ ^ j / t := h
    _ ≤ |c| * ‖Gw‖ * ℓ ^ j / t := by gcongr; exact le_abs_self c
    _ = |c| * ℓ ^ j * (1 / t) * ‖Gw‖ := by ring

theorem log_ratio_le {t : ℝ} (ht : 2 ≤ t) :
    ‖(Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ 1 + Real.log t := by
  have ht0 : 0 < t := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, Real.log_div ht0.ne' hpi.ne', abs_le]
  have h1 : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have h2 : Real.log (2 * Real.pi) ≤ Real.log 8 :=
    Real.log_le_log hpi (by linarith [Real.pi_lt_four])
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h3 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have h4 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  constructor <;> linarith

theorem one_le_ell {t : ℝ} (ht : 2 ≤ t) : 1 ≤ 1 + Real.log t := by
  linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)]

theorem A_ii (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    {b : ℕ → ℂ} (hb : LSeries.abscissaOfAbsConv b ≤ 1) (m : ℕ) {T : ℝ} (hT : 2 ≤ T) :
    IntervalIntegrable (fun t : ℝ => LSeries b (5 / 4 - t * I) * G (5 / 4 - t * I) *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) volume 2 T := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hT] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  apply ContinuousAt.continuousWithinAt
  have hre : (0 : ℝ) < (5 / 4 - t * I : ℂ).re := by norm_num
  have hGc : ContinuousAt (fun t : ℝ => G (5 / 4 - t * I)) t :=
    ((G_diff G hG).differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds hre)).continuousAt.comp
      (f := fun t : ℝ => (5 / 4 - t * I : ℂ)) (by fun_prop)
  have hlog : ContinuousAt (fun t : ℝ => (Real.log (t / (2 * Real.pi)) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (by positivity)).comp (f := fun t : ℝ => t / (2 * Real.pi))
        (by fun_prop))
  exact ((lseries_contAt hb t).mul hGc).mul (hlog.pow m)

theorem err_pointwise (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    (n : ℕ) (hn : 1 ≤ n) (C3 : ℕ → ℝ)
    (hC3 : ∀ j : ℕ, ∀ t : ℝ, 2 ≤ t → ‖iteratedDeriv j G (5 / 4 - t * I) -
      G (5 / 4 - t * I) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
        C3 j * ‖G (5 / 4 - t * I)‖ * (1 + Real.log t) ^ j / t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ t →
      ‖logDeriv riemannZeta (-1 / 4 + t * I) * iteratedDeriv n riemannZeta (-1 / 4 + t * I) -
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * (-1) ^ j) *
          (LSeries (LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
              (LSeries.logMul^[n - j] 1)) (5 / 4 - t * I) * G (5 / 4 - t * I) *
              (Real.log (t / (2 * Real.pi)) : ℂ) ^ j -
            LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I) * G (5 / 4 - t * I) *
              (Real.log (t / (2 * Real.pi)) : ℂ) ^ (j + 1))‖ ≤
        K * ‖G (5 / 4 - t * I)‖ * (1 + Real.log t) ^ (n + 1) * (1 / t) := by
  obtain ⟨BΛ, hBΛ0, hBΛ⟩ := lseries_bound absc_vonMangoldt
  choose B hB0 hB using fun k => lseries_bound (absc_logPow k)
  set Cs := ∑ j ∈ Finset.range (n + 1), |C3 j| with hCs
  set Bs := ∑ k ∈ Finset.range (n + 1), B k with hBs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun k _ => hB0 k
  have hCj : ∀ j ≤ n, |C3 j| ≤ Cs := fun j hj =>
    Finset.single_le_sum (f := fun j => |C3 j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hBk : ∀ k ≤ n, B k ≤ Bs := fun k hk =>
    Finset.single_le_sum (f := B) (fun k _ => hB0 k) (Finset.mem_range.mpr (by omega))
  set K0 := Cs * (1 + Cs) + (BΛ + 1) * Cs with hK0
  have hK00 : 0 ≤ K0 :=
    add_nonneg (mul_nonneg hCs0 (by linarith)) (mul_nonneg (by linarith) hCs0)
  refine ⟨2 ^ n * (Bs * K0), mul_nonneg (by positivity) (mul_nonneg hBs0 hK00), fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hw : 1 < (5 / 4 - t * I : ℂ).re := by simp; norm_num
  have hG0 := G_ne_zero G hG ht0
  have hDc : ∀ k, LSeries (LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      (LSeries.logMul^[k] 1)) (5 / 4 - t * I) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 - t * I) *
        LSeries (LSeries.logMul^[k] 1) (5 / 4 - t * I) := fun k =>
    LSeries_convolution' (ArithmeticFunction.LSeriesSummable_vonMangoldt hw)
      (summable_of_absc (absc_logPow k) hw)
  rw [integrand_eq G hG n ht0, ← iteratedDeriv_one,
    decomp n (G (5 / 4 - t * I))
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 - t * I))
      (Real.log (t / (2 * Real.pi)) : ℂ) (fun j => iteratedDeriv j G (5 / 4 - t * I))
      (fun k => LSeries (LSeries.logMul^[k] 1) (5 / 4 - t * I))
      (fun k => LSeries (LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
        (LSeries.logMul^[k] 1)) (5 / 4 - t * I)) hG0 hDc]
  have hℓ := one_le_ell ht
  have hx0 : 0 ≤ 1 / t := by positivity
  have hx1 : 1 / t ≤ 1 := by rw [div_le_one ht0]; linarith
  have hL := log_ratio_le ht
  have hP : ∀ j ≤ n, ‖iteratedDeriv j G (5 / 4 - t * I) / G (5 / 4 - t * I) -
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤ Cs * (1 + Real.log t) ^ j * (1 / t) := by
    intro j hj
    refine (ratio_bound j hG0 ht0 (hC3 j t ht) (by linarith)).trans ?_
    have hpj : 0 ≤ (1 + Real.log t) ^ j := pow_nonneg (by linarith) j
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCj j hj) hpj) hx0
  have hP1 : ‖iteratedDeriv 1 G (5 / 4 - t * I) / G (5 / 4 - t * I) -
      (Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ Cs * (1 + Real.log t) * (1 / t) := by
    simpa only [pow_one] using hP 1 hn
  refine (norm_sum_le _ _).trans ?_
  have hGn := norm_nonneg (G (5 / 4 - t * I))
  have hterm : ∀ j ∈ Finset.range (n + 1), ‖(n.choose j : ℂ) * (-1) ^ j * G (5 / 4 - t * I) *
        LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I) *
        ((-(iteratedDeriv 1 G (5 / 4 - t * I) / G (5 / 4 - t * I)) +
            LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 - t * I)) *
          (iteratedDeriv j G (5 / 4 - t * I) / G (5 / 4 - t * I)) -
          (-(Real.log (t / (2 * Real.pi)) : ℂ) +
            LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ j)‖ ≤
        (n.choose j : ℝ) *
          (‖G (5 / 4 - t * I)‖ * (Bs * (K0 * (1 + Real.log t) ^ (n + 1) * (1 / t)))) := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Complex.norm_natCast, mul_assoc, mul_assoc]
    have hD : ‖LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I)‖ ≤ Bs :=
      (hB (n - j) t).trans (hBk (n - j) (by omega))
    have hX := term_bound j n hj' hℓ hx0 hx1 hCs0 hBΛ0 hL hP1 (hP j hj') (hBΛ t)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hGn) (by positivity)
    exact mul_le_mul hD hX (norm_nonneg _) hBs0
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have hs : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hs]
  ring

theorem err_integral (G : ℂ → ℂ)
    (hG : G = fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2))
    (n : ℕ) (hn : 1 ≤ n) (C3 : ℕ → ℝ)
    (hC3 : ∀ j : ℕ, ∀ t : ℝ, 2 ≤ t → ‖iteratedDeriv j G (5 / 4 - t * I) -
      G (5 / 4 - t * I) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ j‖ ≤
        C3 j * ‖G (5 / 4 - t * I)‖ * (1 + Real.log t) ^ j / t)
    (CG : ℝ) (hCG : ∀ t : ℝ, 2 ≤ t → ‖G (5 / 4 - t * I)‖ ≤ CG * t ^ (3 / 4 : ℝ)) :
    (fun T : ℝ => (∫ t : ℝ in (2 : ℝ)..T,
      (logDeriv riemannZeta (-1 / 4 + t * I) * iteratedDeriv n riemannZeta (-1 / 4 + t * I) -
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * (-1) ^ j) *
          (LSeries (LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
              (LSeries.logMul^[n - j] 1)) (5 / 4 - t * I) * G (5 / 4 - t * I) *
              (Real.log (t / (2 * Real.pi)) : ℂ) ^ j -
            LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I) * G (5 / 4 - t * I) *
              (Real.log (t / (2 * Real.pi)) : ℂ) ^ (j + 1)))) / (2 * Real.pi)) =O[atTop]
      (fun T : ℝ => T ^ (3 / 4 : ℝ) * Real.log T ^ (n + 1)) := by
  obtain ⟨K, hK0, hK⟩ := err_pointwise G hG n hn C3 hC3
  have hCG0 : 0 ≤ CG := by
    have h := (norm_nonneg _).trans (hCG 2 le_rfl)
    have h2 : (0 : ℝ) < 2 ^ (3 / 4 : ℝ) := by positivity
    rcases lt_or_ge CG 0 with hc | hc
    · have := mul_neg_of_neg_of_pos hc h2
      linarith
    · exact hc
  have hKC : 0 ≤ K * CG := mul_nonneg hK0 hCG0
  refine IsBigO.of_bound (K * CG * (4 / 3) * 2 ^ (n + 1)) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hT2 : 2 ≤ T := le_trans he2 hT
  have hT0 : 0 < T := by linarith
  have hlT : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).mpr hT
  have hpt : ∀ t ∈ Set.Ioc (2 : ℝ) T,
      ‖logDeriv riemannZeta (-1 / 4 + t * I) * iteratedDeriv n riemannZeta (-1 / 4 + t * I) -
        ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * (-1) ^ j) *
          (LSeries (LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
              (LSeries.logMul^[n - j] 1)) (5 / 4 - t * I) * G (5 / 4 - t * I) *
              (Real.log (t / (2 * Real.pi)) : ℂ) ^ j -
            LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I) * G (5 / 4 - t * I) *
              (Real.log (t / (2 * Real.pi)) : ℂ) ^ (j + 1))‖ ≤
        K * CG * (1 + Real.log T) ^ (n + 1) * t ^ (-1 / 4 : ℝ) := by
    intro t ht
    have ht2 : 2 ≤ t := ht.1.le
    have ht0 : 0 < t := by linarith
    have h1 := hK t ht2
    have hGt := hCG t ht2
    have hl0 : 0 ≤ 1 + Real.log t := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ t)]
    have hℓ : 1 + Real.log t ≤ 1 + Real.log T := by linarith [Real.log_le_log ht0 ht.2]
    have hpow : (1 + Real.log t) ^ (n + 1) ≤ (1 + Real.log T) ^ (n + 1) :=
      pow_le_pow_left₀ hl0 hℓ _
    have hrp : t ^ (3 / 4 : ℝ) * (1 / t) = t ^ (-1 / 4 : ℝ) := by
      rw [show (-1 / 4 : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one ht0.ne']
      ring
    have hx0 : 0 ≤ 1 / t := by positivity
    calc _ ≤ K * ‖G (5 / 4 - t * I)‖ * (1 + Real.log t) ^ (n + 1) * (1 / t) := h1
      _ ≤ K * (CG * t ^ (3 / 4 : ℝ)) * (1 + Real.log T) ^ (n + 1) * (1 / t) := by
        refine mul_le_mul_of_nonneg_right ?_ hx0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hGt hK0) hpow (pow_nonneg hl0 _)
          (mul_nonneg hK0 (mul_nonneg hCG0 (by positivity)))
      _ = K * CG * (1 + Real.log T) ^ (n + 1) * t ^ (-1 / 4 : ℝ) := by rw [← hrp]; ring
  have hint : IntervalIntegrable
      (fun t : ℝ => K * CG * (1 + Real.log T) ^ (n + 1) * t ^ (-1 / 4 : ℝ)) volume 2 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le hT2 (ae_of_all _ hpt) hint
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))] at hle
  have h34 : (-1 / 4 : ℝ) + 1 = 3 / 4 := by norm_num
  rw [h34] at hle
  have hTr : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hT34 : 0 ≤ T ^ (3 / 4 : ℝ) := by positivity
  have hℓT0 : 0 ≤ 1 + Real.log T := by linarith
  have hpowT : (1 + Real.log T) ^ (n + 1) ≤ 2 ^ (n + 1) * Real.log T ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hℓT0 (by linarith) _
  have hlogpow : 0 ≤ Real.log T ^ (n + 1) := pow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hT34 hlogpow)]
  refine (OMA.R_arxiv_2509_07792_R1_H2_R1.norm_div_two_pi_le _).trans (hle.trans ?_)
  have hq : (T ^ (3 / 4 : ℝ) - 2 ^ (3 / 4 : ℝ)) / (3 / 4) ≤ 4 / 3 * T ^ (3 / 4 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hq0 : 0 ≤ (T ^ (3 / 4 : ℝ) - 2 ^ (3 / 4 : ℝ)) / (3 / 4) := by
    have : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ T ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hT2 (by norm_num)
    apply div_nonneg <;> linarith
  calc K * CG * (1 + Real.log T) ^ (n + 1) * ((T ^ (3 / 4 : ℝ) - 2 ^ (3 / 4 : ℝ)) / (3 / 4))
      ≤ K * CG * (2 ^ (n + 1) * Real.log T ^ (n + 1)) * (4 / 3 * T ^ (3 / 4 : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpowT hKC) hq hq0 ?_
        exact mul_nonneg hKC (mul_nonneg (by positivity) hlogpow)
    _ = K * CG * (4 / 3) * 2 ^ (n + 1) * (T ^ (3 / 4 : ℝ) * Real.log T ^ (n + 1)) := by ring

theorem collapse_complex (n : ℕ) (hn : 1 ≤ n) (N : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * (-1) ^ j) *
      (LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          (LSeries.logMul^[n - j] 1) N * (Real.log N : ℂ) ^ j -
        (LSeries.logMul^[n - j] 1) N * (Real.log N : ℂ) ^ (j + 1)) =
      (((-1) ^ n * ∑ d ∈ N.divisors, ArithmeticFunction.vonMangoldt d * Real.log d ^ n : ℝ) : ℂ) := by
  rw [← collapse_real n hn N]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conv_apply, logMul_iter_one]
  push_cast
  ring

theorem collapse_sum (n : ℕ) (hn : 1 ≤ n) (X : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℂ) * (-1) ^ j) *
      (∑ N ∈ Finset.Icc 1 X, LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
          (LSeries.logMul^[n - j] 1) N * (Real.log N : ℂ) ^ j -
        ∑ N ∈ Finset.Icc 1 X, (LSeries.logMul^[n - j] 1) N * (Real.log N : ℂ) ^ (j + 1)) =
      (((-1) ^ n * ∑ N ∈ Finset.Icc 1 X, ∑ d ∈ N.divisors,
        ArithmeticFunction.vonMangoldt d * Real.log d ^ n : ℝ) : ℂ) := by
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [collapse_complex n hn N, Finset.mul_sum]

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2509_07792_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hn
  set G : ℂ → ℂ := fun w => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w * cos (Real.pi * w / 2)
    with hG
  obtain ⟨CG, hCG⟩ := h2
  choose C3 hC3 using h3
  have hE := err_integral G hG n hn C3 hC3 CG hCG
  set c : ℕ → ℂ := fun j => (n.choose j : ℂ) * (-1) ^ j with hc
  set A1 : ℕ → ℝ → ℂ := fun j t => LSeries (LSeries.logMul^[n - j] 1) (5 / 4 - t * I) *
    G (5 / 4 - t * I) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ (j + 1) with hA1
  set A2 : ℕ → ℝ → ℂ := fun j t => LSeries (LSeries.convolution
    (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (LSeries.logMul^[n - j] 1)) (5 / 4 - t * I) *
    G (5 / 4 - t * I) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ j with hA2
  set S1 : ℕ → ℝ → ℂ := fun j T => ∑ N ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
    (LSeries.logMul^[n - j] 1) N * (Real.log N : ℂ) ^ (j + 1) with hS1
  set S2 : ℕ → ℝ → ℂ := fun j T => ∑ N ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊,
    LSeries.convolution (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      (LSeries.logMul^[n - j] 1) N * (Real.log N : ℂ) ^ j with hS2
  set g1 : ℕ → ℝ → ℂ := fun j T => (∫ t : ℝ in (2 : ℝ)..T, A1 j t) / (2 * Real.pi) - S1 j T
    with hg1
  set g2 : ℕ → ℝ → ℂ := fun j T => (∫ t : ℝ in (2 : ℝ)..T, A2 j t) / (2 * Real.pi) - S2 j T
    with hg2
  set Sr : ℝ → ℝ := fun X => ∑ N ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ N.divisors,
    ArithmeticFunction.vonMangoldt d * Real.log d ^ n with hSr
  set E : ℝ → ℝ := fun T => T ^ (3 / 4 : ℝ) * Real.log T ^ (n + 1) with hEdef
  have hO1 : ∀ j ∈ Finset.range (n + 1), g1 j =O[atTop] E := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (h1 _ 1 (n - j) (j + 1) (logPow_hyp (n - j))).trans (bigO_pow_mono (by omega))
  have hO2 : ∀ j ∈ Finset.range (n + 1), g2 j =O[atTop] E := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (h1 _ 1 (n - j + 1) j (conv_hyp (n - j))).trans (bigO_pow_mono (by omega))
  have hR : (fun T : ℝ => ∑ j ∈ Finset.range (n + 1), c j * (g2 j T - g1 j T)) =O[atTop] E := by
    have := IsBigO.sum (s := Finset.range (n + 1)) (A := fun j T => c j * (g2 j T - g1 j T))
      (fun j hj => ((hO2 j hj).sub (hO1 j hj)).const_mul_left (c j))
    refine this.congr' (Eventually.of_forall fun T => ?_) EventuallyEq.rfl
    rw [Finset.sum_apply]
  have hk : Tendsto (fun T : ℝ => T / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have hQ : (fun T : ℝ => (((-1) ^ (n + 1) * Sr (T / (2 * Real.pi)) : ℝ) : ℂ)) ~[atTop]
      (fun T : ℝ => (((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ)) := by
    have hc4 := (h4 n).comp_tendsto hk
    have hm := (IsEquivalent.refl (u := fun _ : ℝ => ((-1 : ℝ)) ^ (n + 1)) (l := atTop)).mul hc4
    have hcast := isEquivalent_ofReal hm
    refine hcast.congr_right (Eventually.of_forall fun T => ?_)
    simp only [Pi.mul_apply, Function.comp_apply]
    congr 1
    ring
  have hdiff : (fun T : ℝ => -(∫ y : ℝ in (2 : ℝ)..T, logDeriv riemannZeta (-1 / 4 + y * I) *
        iteratedDeriv n riemannZeta (-1 / 4 + y * I)) / (2 * Real.pi) -
        (((-1) ^ (n + 1) * Sr (T / (2 * Real.pi)) : ℝ) : ℂ)) =ᶠ[atTop]
      (fun T : ℝ => -(∑ j ∈ Finset.range (n + 1), c j * (g2 j T - g1 j T)) -
        (∫ t : ℝ in (2 : ℝ)..T,
          (logDeriv riemannZeta (-1 / 4 + t * I) * iteratedDeriv n riemannZeta (-1 / 4 + t * I) -
            ∑ j ∈ Finset.range (n + 1), c j * (A2 j t - A1 j t))) / (2 * Real.pi)) := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hI := OMA.R_arxiv_2509_07792_R1_H2_R1.ii_left n (u := 2) (v := T) (by norm_num)
      (by linarith)
    have hA1i : ∀ j, IntervalIntegrable (A1 j) volume 2 T := fun j =>
      A_ii G hG (absc_logPow (n - j)) (j + 1) hT
    have hA2i : ∀ j, IntervalIntegrable (A2 j) volume 2 T := fun j =>
      A_ii G hG (absc_conv (n - j)) j hT
    have hMi : IntervalIntegrable (fun t => ∑ j ∈ Finset.range (n + 1), c j * (A2 j t - A1 j t))
        volume 2 T := by
      have := IntervalIntegrable.sum (Finset.range (n + 1))
        (f := fun j t => c j * (A2 j t - A1 j t)) (fun j _ => ((hA2i j).sub (hA1i j)).const_mul _)
      rw [Finset.sum_fn] at this
      exact this
    have hsplit := intervalIntegral.integral_sub hI hMi
    have hMain : (∫ t : ℝ in (2 : ℝ)..T, ∑ j ∈ Finset.range (n + 1), c j * (A2 j t - A1 j t)) =
        ∑ j ∈ Finset.range (n + 1), c j * ((∫ t : ℝ in (2 : ℝ)..T, A2 j t) -
          ∫ t : ℝ in (2 : ℝ)..T, A1 j t) := by
      rw [intervalIntegral.integral_finsetSum fun j _ => ((hA2i j).sub (hA1i j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hA2i j) (hA1i j)]
    have hcol : ∑ j ∈ Finset.range (n + 1), c j * (S2 j T - S1 j T) =
        (((-1) ^ n * Sr (T / (2 * Real.pi)) : ℝ) : ℂ) :=
      collapse_sum n hn ⌊T / (2 * Real.pi)⌋₊
    have hd : ∑ j ∈ Finset.range (n + 1), c j * (g2 j T - g1 j T) =
        (∑ j ∈ Finset.range (n + 1), c j * ((∫ t : ℝ in (2 : ℝ)..T, A2 j t) -
          ∫ t : ℝ in (2 : ℝ)..T, A1 j t)) / (2 * Real.pi) -
        ∑ j ∈ Finset.range (n + 1), c j * (S2 j T - S1 j T) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hg1, hg2]
      ring
    rw [hd, hsplit, ← hMain, hcol]
    generalize (∫ y : ℝ in (2 : ℝ)..T, logDeriv riemannZeta (-1 / 4 + y * I) *
      iteratedDeriv n riemannZeta (-1 / 4 + y * I)) = J1
    generalize (∫ t : ℝ in (2 : ℝ)..T,
      ∑ j ∈ Finset.range (n + 1), c j * (A2 j t - A1 j t)) = J2
    push_cast
    ring
  have hsmall : (fun T : ℝ => -(∫ y : ℝ in (2 : ℝ)..T, logDeriv riemannZeta (-1 / 4 + y * I) *
        iteratedDeriv n riemannZeta (-1 / 4 + y * I)) / (2 * Real.pi) -
        (((-1) ^ (n + 1) * Sr (T / (2 * Real.pi)) : ℝ) : ℂ)) =o[atTop]
      (fun T : ℝ => (((-1) ^ (n + 1) / (n + 1 : ℝ) * (T / (2 * Real.pi)) *
        Real.log (T / (2 * Real.pi)) ^ (n + 1) : ℝ) : ℂ)) := by
    have hO := (hR.neg_left.sub hE).congr' hdiff.symm EventuallyEq.rfl
    exact hO.trans_isLittleO ((E_isLittleO n).trans (id_isLittleO_main n))
  have hfin := hQ.add_isLittleO hsmall
  refine hfin.congr_left (Eventually.of_forall fun T => ?_)
  simp only [Pi.add_apply]
  ring

end OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1
