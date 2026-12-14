import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1:
Exterior Parseval lower bound on regular lemniscate levels `r > 1` (`lem:exterior-parseval`).
-/

namespace OMA.Erdos114ExteriorParseval

open Polynomial MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Real

noncomputable section

private lemma eq_of_hasDerivAt_zero_on_convex {s : Set ℝ} (hs : Convex ℝ s)
    {f : ℝ → ℂ} (hf : ∀ t ∈ s, HasDerivAt f 0 t) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have h := hs.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 0)
    (fun t ht => (hf t ht).differentiableAt)
    (fun t ht => by rw [(hf t ht).deriv, norm_zero]) hy hx
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/- ### Section 1: Asymptotic inverse ψ and Φ_∞ near ∞ -/

private def R0 (n : ℕ) (Q : ℂ[X]) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1

private def qNorm (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  Q.eval z / z ^ n

private def qDerivNorm (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  Q.derivative.eval z / ((n : ℂ) * z ^ (n - 1))

private def psi (n : ℕ) (Q : ℂ[X]) (z : ℂ) : ℂ :=
  z * (qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ))

private lemma two_le_R0 {n : ℕ} {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    2 ≤ R0 n Q := by
  unfold R0
  rw [Finset.sum_range_succ, ← hdQ, hQ.coeff_natDegree, norm_one]
  have h0 : 0 ≤ ∑ k ∈ Finset.range Q.natDegree, ‖Q.coeff k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma R0_sub_two_eq {n : ℕ} {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    R0 n Q - 2 = ∑ k ∈ Finset.range n, ‖Q.coeff k‖ := by
  unfold R0
  rw [Finset.sum_range_succ, ← hdQ, hQ.coeff_natDegree, norm_one]
  ring

private lemma qNorm_sub_one_le {n : ℕ} (_hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
  have heval : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, hdQ, Finset.sum_range_succ, ← hdQ,
      hQ.coeff_natDegree, one_mul, add_comm]
  have hsub : qNorm n Q z - 1 = ∑ k ∈ Finset.range n, Q.coeff k * (z ^ k / z ^ n) := by
    unfold qNorm
    rw [heval, add_div, div_self hzn0, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsub, R0_sub_two_eq hQ hdQ, Finset.sum_div]
  calc ‖∑ k ∈ Finset.range n, Q.coeff k * (z ^ k / z ^ n)‖
      ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k * (z ^ k / z ^ n)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [norm_mul, norm_div, norm_pow, norm_pow]
        have hpow : ‖z‖ ^ k / ‖z‖ ^ n ≤ 1 / ‖z‖ := by
          rw [div_le_div_iff₀ (pow_pos (by linarith) n) (by linarith), one_mul]
          calc ‖z‖ ^ k * ‖z‖ = ‖z‖ ^ (k + 1) := by rw [pow_succ]
            _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz (by omega)
        calc ‖Q.coeff k‖ * (‖z‖ ^ k / ‖z‖ ^ n)
            ≤ ‖Q.coeff k‖ * (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
          _ = ‖Q.coeff k‖ / ‖z‖ := by ring

private lemma qDerivNorm_sub_one_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖qDerivNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden0 : (n : ℂ) * z ^ (n - 1) ≠ 0 := mul_ne_zero hn0 (pow_ne_zero _ hz0)
  have hdeg_d : Q.derivative.natDegree ≤ n - 1 := by
    calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le _
      _ = n - 1 := by rw [hdQ]
  have heval : Q.derivative.eval z =
      (n : ℂ) * z ^ (n - 1) + ∑ k ∈ Finset.range (n - 1),
        Q.coeff (k + 1) * ((k + 1 : ℕ) : ℂ) * z ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_d),
      Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Polynomial.coeff_derivative, show n - 1 + 1 = n by omega, ← hdQ,
        hQ.coeff_natDegree, one_mul]
      have hcast : ((Q.natDegree - 1 : ℕ) : ℂ) + 1 = (Q.natDegree : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ Q.natDegree)
      rw [hcast]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
  have hsub : qDerivNorm n Q z - 1 =
      ∑ k ∈ Finset.range (n - 1),
        Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1))) := by
    unfold qDerivNorm
    rw [heval, add_div, div_self hden0, add_sub_cancel_left, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsub, R0_sub_two_eq hQ hdQ, Finset.sum_div]
  calc ‖∑ k ∈ Finset.range (n - 1),
          Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1)))‖
      ≤ ∑ k ∈ Finset.range (n - 1),
          ‖Q.coeff (k + 1) * ((((k + 1 : ℕ) : ℂ) / (n : ℂ)) * (z ^ k / z ^ (n - 1)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n - 1), ‖Q.coeff (k + 1)‖ / ‖z‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
          norm_pow, norm_pow]
        have hfrac : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]
          exact Nat.cast_le.mpr (by omega)
        have hpow : ‖z‖ ^ k / ‖z‖ ^ (n - 1) ≤ 1 / ‖z‖ := by
          rw [div_le_div_iff₀ (pow_pos (by linarith) _) (by linarith), one_mul]
          calc ‖z‖ ^ k * ‖z‖ = ‖z‖ ^ (k + 1) := by rw [pow_succ]
            _ ≤ ‖z‖ ^ (n - 1) := pow_le_pow_right₀ hz (by omega)
        have hprod : ((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1)) ≤ 1 / ‖z‖ := by
          calc ((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1))
              ≤ 1 * (1 / ‖z‖) := mul_le_mul hfrac hpow (by positivity) (by positivity)
            _ = 1 / ‖z‖ := one_mul _
        calc ‖Q.coeff (k + 1)‖ * (((k + 1 : ℕ) : ℝ) / (n : ℝ) * (‖z‖ ^ k / ‖z‖ ^ (n - 1)))
            ≤ ‖Q.coeff (k + 1)‖ * (1 / ‖z‖) :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
          _ = ‖Q.coeff (k + 1)‖ / ‖z‖ := by ring
    _ ≤ ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ := by
        have hsum : ∑ k ∈ Finset.range n, ‖Q.coeff k‖ / ‖z‖ =
            (∑ k ∈ Finset.range (n - 1), ‖Q.coeff (k + 1)‖ / ‖z‖) + ‖Q.coeff 0‖ / ‖z‖ := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ']
        rw [hsum]
        have h0 : 0 ≤ ‖Q.coeff 0‖ / ‖z‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith

private lemma mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm (w - 1)
  have h1 : (w - 1).re = w.re - 1 := by simp
  rw [h1] at hre
  linarith [(abs_lt.mp (lt_of_le_of_lt hre hw)).1]

private lemma qNorm_mem_slitPlane {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    qNorm n Q z ∈ Complex.slitPlane := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  apply mem_slitPlane_of_norm_sub_one_lt_one
  calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le hn hQ hdQ hz1
    _ < 1 := by rw [div_lt_one (by linarith)]; linarith

private lemma qDerivNorm_mem_slitPlane {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    qDerivNorm n Q z ∈ Complex.slitPlane := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  apply mem_slitPlane_of_norm_sub_one_lt_one
  calc ‖qDerivNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qDerivNorm_sub_one_le hn hQ hdQ hz1
    _ < 1 := by rw [div_lt_one (by linarith)]; linarith

private lemma psi_pow_n {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    (psi n Q z) ^ n = Q.eval z := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hq_ne : qNorm n Q z ≠ 0 :=
    Complex.slitPlane_ne_zero (qNorm_mem_slitPlane hn hQ hdQ hz)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold psi
  rw [mul_pow, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
  have hmul : (n : ℂ) * (Complex.log (qNorm n Q z) * ((1 : ℂ) / (n : ℂ))) =
      Complex.log (qNorm n Q z) := by
    field_simp [hn0]
  rw [hmul, Complex.exp_log hq_ne]
  unfold qNorm
  exact mul_div_cancel₀ _ (pow_ne_zero n hz0)

private lemma differentiableAt_qNorm {n : ℕ} {Q : ℂ[X]} {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (qNorm n Q) z := by
  unfold qNorm
  exact Q.differentiableAt.div (differentiableAt_id.pow n) (pow_ne_zero n hz)

private lemma differentiableAt_qDerivNorm {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (qDerivNorm n Q) z := by
  unfold qDerivNorm
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Q.derivative.differentiableAt.div
    ((differentiableAt_const _).mul (differentiableAt_id.pow (n - 1)))
    (mul_ne_zero hn0 (pow_ne_zero _ hz))

private lemma differentiableAt_psi {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    DifferentiableAt ℂ (psi n Q) z := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hq_diff : DifferentiableAt ℂ (qNorm n Q) z := differentiableAt_qNorm hz0
  have hcpow : DifferentiableAt ℂ (fun u => (qNorm n Q u) ^ ((1 : ℂ) / (n : ℂ))) z :=
    (hq_diff.hasDerivAt.cpow_const (qNorm_mem_slitPlane hn hQ hdQ hz)).differentiableAt
  exact differentiableAt_id.mul hcpow

private lemma hasDerivAt_psi {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : R0 n Q - 1 < ‖z‖) :
    HasDerivAt (psi n Q)
      (qDerivNorm n Q z * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ)))) z := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : qNorm n Q z ≠ 0 :=
    Complex.slitPlane_ne_zero (qNorm_mem_slitPlane (by omega) hQ hdQ hz)
  have hpsi_diff : DifferentiableAt ℂ (psi n Q) z := differentiableAt_psi (by omega) hQ hdQ hz
  have hpow_eq : (fun u => (psi n Q u) ^ n) =ᶠ[𝓝 z] (fun u => Q.eval u) := by
    have hopen : IsOpen {u : ℂ | R0 n Q - 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact psi_pow_n (by omega) hQ hdQ hu
  have hd1 : HasDerivAt (fun u => (psi n Q u) ^ n)
      ((n : ℂ) * (psi n Q z) ^ (n - 1) * deriv (psi n Q) z) z :=
    ((hasDerivAt_pow n (psi n Q z)).comp z hpsi_diff.hasDerivAt).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun u => (psi n Q u) ^ n) (Q.derivative.eval z) z :=
    (Q.hasDerivAt z).congr_of_eventuallyEq hpow_eq
  have heq : (n : ℂ) * (psi n Q z) ^ (n - 1) * deriv (psi n Q) z = Q.derivative.eval z :=
    hd1.unique hd2
  have hpsi_pow : (psi n Q z) ^ (n - 1) =
      z ^ (n - 1) * (qNorm n Q z) ^ ((1 : ℂ) - 1 / (n : ℂ)) := by
    unfold psi
    rw [mul_pow, Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      ← Complex.exp_nat_mul]
    congr 2
    have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    field_simp [hn0]
  have hpsi_ne : (n : ℂ) * (psi n Q z) ^ (n - 1) ≠ 0 := by
    rw [hpsi_pow]
    refine mul_ne_zero hn0 (mul_ne_zero (pow_ne_zero _ hz0) ?_)
    rw [Complex.cpow_def_of_ne_zero hq_ne]
    exact Complex.exp_ne_zero _
  have hderiv_eq : deriv (psi n Q) z =
      qDerivNorm n Q z * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))) := by
    have h1 : deriv (psi n Q) z = Q.derivative.eval z / ((n : ℂ) * (psi n Q z) ^ (n - 1)) :=
      eq_div_of_mul_eq hpsi_ne (by linear_combination heq)
    rw [h1, hpsi_pow]
    unfold qDerivNorm
    rw [Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hq_ne,
      show Complex.log (qNorm n Q z) * -((1 : ℂ) - 1 / (n : ℂ)) =
        -(Complex.log (qNorm n Q z) * ((1 : ℂ) - 1 / (n : ℂ))) by ring,
      Complex.exp_neg]
    ring
  rw [← hderiv_eq]
  exact hpsi_diff.hasDerivAt

private lemma psi_sub_id_le {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {z : ℂ} (hz : 2 * R0 n Q ≤ ‖z‖) :
    ‖psi n Q z - z‖ ≤ 4 * (R0 n Q - 2) := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hu_le : ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le (by omega) hQ hdQ hz1
  have hu_half : ‖qNorm n Q z - 1‖ ≤ 1 / 2 := by
    calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := hu_le
      _ ≤ (R0 n Q - 2) / (2 * R0 n Q) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) hz
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
  have hlip : ‖(qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1‖ ≤ 4 * ‖qNorm n Q z - 1‖ := by
    let f : ℂ → ℂ := fun w => w ^ ((1 : ℂ) / (n : ℂ))
    have hf1 : f 1 = 1 := Complex.one_cpow _
    have hdiff : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), DifferentiableAt ℂ f w := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hslit : w ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
      exact ((hasDerivAt_id w).cpow_const (c := (1 : ℂ) / (n : ℂ)) hslit).differentiableAt
    have hderiv_le : ∀ w ∈ closedBall (1 : ℂ) (1 / 2), ‖deriv f w‖ ≤ 4 := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hslit : w ∈ Complex.slitPlane := mem_slitPlane_of_norm_sub_one_lt_one (by linarith)
      have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hw_lo : 1 / 2 ≤ ‖w‖ := by
        have h1 : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
        rw [norm_sub_rev] at h1
        linarith
      have hw_hi : ‖w‖ ≤ 3 / 2 := by
        have := norm_add_le (w - 1) 1
        simp only [sub_add_cancel, norm_one] at this
        linarith
      have hd : HasDerivAt f (((1 : ℂ) / (n : ℂ)) * w ^ (((1 : ℂ) / (n : ℂ)) - 1)) w :=
        ((hasDerivAt_id w).cpow_const (c := (1 : ℂ) / (n : ℂ)) hslit).congr_deriv (by simp only [id_eq]; ring)
      rw [hd.deriv, norm_mul, Complex.cpow_sub _ _ hw0, Complex.cpow_one, norm_div (w ^ ((1 : ℂ) / (n : ℂ))) w]
      have hpow_le : ‖w ^ ((1 : ℂ) / (n : ℂ))‖ ≤ 2 := by
        rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp]
        have hre : (Complex.log w * ((1 : ℂ) / (n : ℂ))).re = Real.log ‖w‖ / (n : ℝ) := by
          have h1 : ((1 : ℂ) / (n : ℂ)) = (((1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re]
          ring
        rw [hre]
        have hlog_le : Real.log ‖w‖ / (n : ℝ) ≤ Real.log 2 := by
          by_cases h1 : 1 ≤ ‖w‖
          · have hlog_nn : 0 ≤ Real.log ‖w‖ := Real.log_nonneg h1
            calc Real.log ‖w‖ / (n : ℝ) ≤ Real.log ‖w‖ / 1 :=
                  div_le_div_of_nonneg_left hlog_nn zero_lt_one (Nat.one_le_cast.mpr (by omega))
              _ = Real.log ‖w‖ := div_one _
              _ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
          · have hlog_np : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (by linarith) (le_of_not_ge h1)
            calc Real.log ‖w‖ / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_np (Nat.cast_nonneg n)
              _ ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        calc Real.exp (Real.log ‖w‖ / (n : ℝ)) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog_le
          _ = 2 := Real.exp_log (by norm_num)
      have hcoeff : ‖(1 : ℂ) / (n : ℂ)‖ ≤ 1 := by
        rw [norm_div, norm_one, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr (by omega))]
        exact Nat.one_le_cast.mpr (by omega)
      have hdiv_le : ‖w ^ ((1 : ℂ) / (n : ℂ))‖ / ‖w‖ ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      calc ‖(1 : ℂ) / (n : ℂ)‖ * (‖w ^ ((1 : ℂ) / (n : ℂ))‖ / ‖w‖)
          ≤ 1 * 4 := mul_le_mul hcoeff hdiv_le (by positivity) (by norm_num)
        _ = 4 := one_mul 4
    have hconv := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      hdiff hderiv_le (mem_closedBall_self (by norm_num))
      (by rw [mem_closedBall, dist_eq_norm]; exact hu_half)
    simpa [f, hf1] using hconv
  have hfactor : psi n Q z - z = z * ((qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1) := by
    unfold psi; ring
  rw [hfactor, norm_mul]
  calc ‖z‖ * ‖(qNorm n Q z) ^ ((1 : ℂ) / (n : ℂ)) - 1‖
      ≤ ‖z‖ * (4 * ‖qNorm n Q z - 1‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    _ ≤ ‖z‖ * (4 * ((R0 n Q - 2) / ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le (by norm_num)) (norm_nonneg _)
    _ = 4 * (R0 n Q - 2) := by field_simp [hzpos.ne']

private lemma tendsto_deriv_psi {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) :
    Tendsto (fun z => deriv (psi n Q) z) (comap norm atTop) (𝓝 1) := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hq_tend : Tendsto (qNorm n Q) (comap norm atTop) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((R0 n Q - 2) / ε + 1))] with r hr z hzr
    rw [dist_eq_norm]
    have hz1 : 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_left _ _) hr
    have hz2 : (R0 n Q - 2) / ε + 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_right _ _) hr
    calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le (by omega) hQ hdQ hz1
      _ < ε := by
          rw [div_lt_iff₀ (by linarith)]
          linarith [(div_lt_iff₀ hε).mp (show (R0 n Q - 2) / ε < ‖z‖ by linarith)]
  have hqd_tend : Tendsto (qDerivNorm n Q) (comap norm atTop) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (max 1 ((R0 n Q - 2) / ε + 1))] with r hr z hzr
    rw [dist_eq_norm]
    have hz1 : 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_left _ _) hr
    have hz2 : (R0 n Q - 2) / ε + 1 ≤ ‖z‖ := by rw [hzr]; exact le_trans (le_max_right _ _) hr
    calc ‖qDerivNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qDerivNorm_sub_one_le hn hQ hdQ hz1
      _ < ε := by
          rw [div_lt_iff₀ (by linarith)]
          linarith [(div_lt_iff₀ hε).mp (show (R0 n Q - 2) / ε < ‖z‖ by linarith)]
  have hpow_cont : ContinuousAt (fun w : ℂ => w ^ (-((1 : ℂ) - 1 / (n : ℂ)))) 1 :=
    ((hasDerivAt_id (1 : ℂ)).cpow_const (c := -((1 : ℂ) - 1 / (n : ℂ)))
      (mem_slitPlane_of_norm_sub_one_lt_one (by norm_num))).continuousAt
  have hprod : Tendsto
      (fun z => qDerivNorm n Q z * (qNorm n Q z) ^ (-((1 : ℂ) - 1 / (n : ℂ))))
      (comap norm atTop) (𝓝 1) := by
    have hmul := hqd_tend.mul (hpow_cont.tendsto.comp hq_tend)
    simpa only [Function.comp_def, Complex.one_cpow, mul_one] using hmul
  refine hprod.congr' ?_
  change ∀ᶠ z in comap norm atTop, _
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_gt_atTop (R0 n Q - 1)] with r hr z hzr
  rw [← hzr] at hr
  exact (hasDerivAt_psi hn hQ hdQ hr).deriv.symm

private lemma exists_R1 {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic) (hdQ : Q.natDegree = n) :
    ∃ R1 : ℝ, 2 * R0 n Q ≤ R1 ∧ 8 * (4 * (R0 n Q - 2) + 1) ≤ R1 ∧
      ∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (psi n Q) z - 1‖ ≤ 1 / 2 := by
  have hev := (Metric.tendsto_nhds.mp (tendsto_deriv_psi hn hQ hdQ)) (1 / 2) (by norm_num)
  rw [Filter.eventually_comap] at hev
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (max (2 * R0 n Q) (8 * (4 * (R0 n Q - 2) + 1))) M,
    le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro z hz
  have hlt := hM ‖z‖ (le_trans (le_max_right _ _) hz) z rfl
  rw [dist_eq_norm] at hlt
  exact hlt.le

private lemma exists_unique_psi_eq {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {R1 : ℝ}
    (_hR1_a : 2 * R0 n Q ≤ R1) (hR1_b : 8 * (4 * (R0 n Q - 2) + 1) ≤ R1)
    (hR1_d : ∀ z : ℂ, R1 ≤ ‖z‖ → ‖deriv (psi n Q) z - 1‖ ≤ 1 / 2)
    {w : ℂ} (hw : 2 * R1 ≤ ‖w‖) :
    ∃! z : ℂ, z ∈ closedBall w (R1 / 2) ∧ psi n Q z = w := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  have hR1_pos : 0 < R1 := by linarith
  let B : Set ℂ := closedBall w (R1 / 2)
  let T : ℂ → ℂ := fun z => z - psi n Q z + w
  have hB_ge : ∀ z ∈ B, R1 ≤ ‖z‖ := by
    intro z hz
    have hz_norm : ‖z - w‖ ≤ R1 / 2 := by simpa [B, mem_closedBall, dist_eq_norm] using hz
    have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    rw [norm_sub_rev] at h1
    linarith
  have hT_lip : ∀ x ∈ B, ∀ y ∈ B, ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall w (R1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (f := T) (C := 1 / 2)
      (fun z hz => by
        have hzR : R0 n Q - 1 < ‖z‖ := by linarith [hB_ge z hz]
        exact (differentiableAt_id.sub (differentiableAt_psi (by omega) hQ hdQ hzR)).add
          (differentiableAt_const w))
      (fun z hz => by
        have hzR : R0 n Q - 1 < ‖z‖ := by linarith [hB_ge z hz]
        have hd : HasDerivAt T (1 - deriv (psi n Q) z) z :=
          ((hasDerivAt_id z).sub (differentiableAt_psi (by omega) hQ hdQ hzR).hasDerivAt).add_const w
        rw [hd.deriv, norm_sub_rev]
        exact hR1_d z (hB_ge z hz))
      hy hx
  have hTw : ‖T w - w‖ ≤ R1 / 8 := by
    have h1 : T w - w = -(psi n Q w - w) := by simp [T]
    rw [h1, norm_neg]
    calc ‖psi n Q w - w‖ ≤ 4 * (R0 n Q - 2) := psi_sub_id_le hn hQ hdQ (by linarith)
      _ ≤ R1 / 8 := by linarith
  have hT_maps : ∀ z ∈ B, T z ∈ B := by
    intro z hz
    have hz_norm : ‖z - w‖ ≤ R1 / 2 := by simpa [B, mem_closedBall, dist_eq_norm] using hz
    rw [show T z ∈ B ↔ ‖T z - w‖ ≤ R1 / 2 by simp [B, mem_closedBall, dist_eq_norm]]
    calc ‖T z - w‖ = ‖(T z - T w) + (T w - w)‖ := by ring_nf
      _ ≤ ‖T z - T w‖ + ‖T w - w‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖z - w‖ + R1 / 8 := add_le_add (hT_lip z hz w (mem_closedBall_self (by linarith))) hTw
      _ ≤ (1 / 2) * (R1 / 2) + R1 / 8 := by linarith
      _ ≤ R1 / 2 := by linarith
  let f : B → B := fun z => ⟨T z.1, hT_maps z.1 z.2⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [f, Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  let x₀ : B := ⟨w, mem_closedBall_self (by linarith)⟩
  have : Nonempty B := ⟨x₀⟩
  obtain ⟨z, hz_fix, _, _⟩ := hcontr.exists_fixedPoint x₀ (by simp)
  refine ⟨z.1, ⟨z.2, ?_⟩, ?_⟩
  · have hfix : T z.1 = z.1 := congrArg Subtype.val hz_fix
    simp only [T] at hfix
    linear_combination -hfix
  · intro y ⟨hyB, hypsi⟩
    have hfix_y : f ⟨y, hyB⟩ = ⟨y, hyB⟩ := by ext; simp [f, T, hypsi]
    exact congrArg Subtype.val ((hcontr.fixedPoint_unique hfix_y).trans (hcontr.fixedPoint_unique hz_fix).symm)

private lemma hasDerivAt_of_Q_comp_eq_pow {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    {f : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hcont : ContinuousAt f w₀)
    (heq : ∀ᶠ w in 𝓝 w₀, Q.eval (f w) = w ^ n)
    (hQ' : Q.derivative.eval (f w₀) ≠ 0) :
    HasDerivAt f ((n : ℂ) * w₀ ^ (n - 1) / Q.derivative.eval (f w₀)) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hpow_d : HasDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * w₀ ^ (n - 1)) w₀ :=
    hasDerivAt_pow n w₀
  have hpow_slope := hasDerivAt_iff_tendsto_slope.mp hpow_d
  have hQ_slope := hasDerivAt_iff_tendsto_slope.mp (Q.hasDerivAt (f w₀))
  have hpow_ne : (n : ℂ) * w₀ ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw₀)
  have hslope_ne : ∀ᶠ w in 𝓝[≠] w₀, slope (fun u : ℂ => u ^ n) w₀ w ≠ 0 :=
    hpow_slope.eventually_ne hpow_ne
  have hf_ne : ∀ᶠ w in 𝓝[≠] w₀, f w ≠ f w₀ := by
    have h2 : ∀ᶠ w in 𝓝[≠] w₀, Q.eval (f w) = w ^ n := heq.filter_mono nhdsWithin_le_nhds
    have h0 : Q.eval (f w₀) = w₀ ^ n := heq.self_of_nhds
    filter_upwards [hslope_ne, h2, self_mem_nhdsWithin] with w hsw hQw hwne
    intro hfw
    apply hsw
    rw [slope_def_field, ← hQw, hfw, h0, sub_self, zero_div]
  have hf_tend_punct : Tendsto f (𝓝[≠] w₀) (𝓝[≠] (f w₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont.tendsto.mono_left nhdsWithin_le_nhds) hf_ne
  have hden_tend : Tendsto (fun w => slope Q.eval (f w₀) (f w)) (𝓝[≠] w₀)
      (𝓝 (Q.derivative.eval (f w₀))) :=
    hQ_slope.comp hf_tend_punct
  have hquot_tend := hpow_slope.div hden_tend hQ'
  refine hquot_tend.congr' ?_
  have h2 : ∀ᶠ w in 𝓝[≠] w₀, Q.eval (f w) = w ^ n := heq.filter_mono nhdsWithin_le_nhds
  have h0 : Q.eval (f w₀) = w₀ ^ n := heq.self_of_nhds
  filter_upwards [hslope_ne, hf_ne, h2, self_mem_nhdsWithin] with w hsw hfw hQw hwne
  have hsub_ne : f w - f w₀ ≠ 0 := sub_ne_zero.mpr hfw
  have hwsub_ne : w - w₀ ≠ 0 := sub_ne_zero.mpr hwne
  have hpow_sub_ne : w ^ n - w₀ ^ n ≠ 0 := by
    intro h0'; apply hsw; rw [slope_def_field, h0', zero_div]
  simp only [Pi.div_apply, slope_def_field, hQw, h0]
  field_simp [hsub_ne, hwsub_ne, hpow_sub_ne]

/- ### Section 2: Inductive radial continuation to Φ on {r₀ < ‖w‖}, injectivity, and square-root g -/

private lemma compact_preimage_annulus {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {a b : ℝ} (_hb : 0 ≤ b) :
    IsCompact {z : ℂ | a ≤ ‖Q.eval z‖ ∧ ‖Q.eval z‖ ≤ b} := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  let B : ℝ := max (2 * R0 n Q) (2 * b + 2)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) B) ?_ ?_
  · exact (isClosed_le continuous_const Q.continuous.norm).inter
      (isClosed_le Q.continuous.norm continuous_const)
  · intro z hz
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt
    have hgt' : B < ‖z‖ := lt_of_not_ge hgt
    have hz1 : 2 * R0 n Q ≤ ‖z‖ := le_trans (le_max_left _ _) hgt'.le
    have hz2 : 2 * b + 2 < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hgt'
    have hu : ‖qNorm n Q z - 1‖ ≤ 1 / 2 := by
      calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le (by omega) hQ hdQ (by linarith)
        _ ≤ (R0 n Q - 2) / (2 * R0 n Q) :=
            div_le_div_of_nonneg_left (by linarith) (by linarith) hz1
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hq_lo : 1 / 2 ≤ ‖qNorm n Q z‖ := by
      have h1 : 1 - ‖qNorm n Q z‖ ≤ ‖1 - qNorm n Q z‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (qNorm n Q z)
      rw [norm_sub_rev] at h1
      linarith
    have hzn : ‖z‖ ≤ ‖z‖ ^ n := by
      calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖z‖ ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    have hQ_lo : 1 / 2 * ‖z‖ ^ n ≤ ‖Q.eval z‖ := by
      unfold qNorm at hq_lo
      rw [norm_div, norm_pow, le_div_iff₀ (pow_pos (by linarith) n)] at hq_lo
      exact hq_lo
    linarith [hz.2]

private lemma newton_contraction_on_compact {Q : ℂ[X]} {K : Set ℂ} {c M ρ : ℝ}
    (hc_pos : 0 < c) (hM_pos : 0 < M) (hρ_pos : 0 < ρ)
    (hMρ : M * ρ ≤ c / 2)
    (hc_le : ∀ z ∈ K, c ≤ ‖Q.derivative.eval z‖)
    (hM_le : ∀ z₀ ∈ K, ∀ z ∈ closedBall z₀ ρ, ‖Q.derivative.derivative.eval z‖ ≤ M) :
    (∀ z₀ ∈ K, ∀ v : ℂ, ‖v - Q.eval z₀‖ ≤ c * ρ / 2 →
      ∃! z : ℂ, z ∈ closedBall z₀ ρ ∧ Q.eval z = v) ∧
    (∀ z₀ ∈ K, ∀ v₁ v₂ z₁ z₂ : ℂ,
      z₁ ∈ closedBall z₀ ρ → Q.eval z₁ = v₁ →
      z₂ ∈ closedBall z₀ ρ → Q.eval z₂ = v₂ →
      ‖z₁ - z₂‖ ≤ (2 / c) * ‖v₁ - v₂‖) := by
  have hS0_lip : ∀ z₀ ∈ K, ∀ x ∈ closedBall z₀ ρ, ∀ y ∈ closedBall z₀ ρ,
      ‖(x - Q.eval x / Q.derivative.eval z₀) - (y - Q.eval y / Q.derivative.eval z₀)‖ ≤
      (1 / 2 : ℝ) * ‖x - y‖ := by
    intro z₀ hz₀ x hx y hy
    have hQz0_ne : Q.derivative.eval z₀ ≠ 0 := by
      have := hc_le z₀ hz₀; intro h0; rw [h0, norm_zero] at this; linarith
    exact (convex_closedBall z₀ ρ).norm_image_sub_le_of_norm_deriv_le
      (f := fun z => z - Q.eval z / Q.derivative.eval z₀) (C := 1 / 2)
      (fun z _ => differentiableAt_id.sub (Q.differentiableAt.div_const _))
      (fun z hz => by
        have hd : HasDerivAt (fun u => u - Q.eval u / Q.derivative.eval z₀)
            (1 - Q.derivative.eval z / Q.derivative.eval z₀) z :=
          (hasDerivAt_id z).sub ((Q.hasDerivAt z).div_const _)
        rw [hd.deriv]
        have hsub : 1 - Q.derivative.eval z / Q.derivative.eval z₀ =
            (Q.derivative.eval z₀ - Q.derivative.eval z) / Q.derivative.eval z₀ := by
          field_simp [hQz0_ne]
        rw [hsub, norm_div]
        have hdiff_le : ‖Q.derivative.eval z₀ - Q.derivative.eval z‖ ≤ M * ρ := by
          rw [norm_sub_rev]
          have hconv := (convex_closedBall z₀ ρ).norm_image_sub_le_of_norm_deriv_le
            (f := fun u => Q.derivative.eval u) (C := M)
            (fun u _ => Q.derivative.differentiableAt)
            (fun u hu => by rw [(Q.derivative.hasDerivAt u).deriv]; exact hM_le z₀ hz₀ u hu)
            (mem_closedBall_self hρ_pos.le) hz
          have hz_norm : ‖z - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
          calc ‖Q.derivative.eval z - Q.derivative.eval z₀‖ ≤ M * ‖z - z₀‖ := hconv
            _ ≤ M * ρ := mul_le_mul_of_nonneg_left hz_norm hM_pos.le
        calc ‖Q.derivative.eval z₀ - Q.derivative.eval z‖ / ‖Q.derivative.eval z₀‖
            ≤ (M * ρ) / c := div_le_div₀ (by positivity) hdiff_le hc_pos (hc_le z₀ hz₀)
          _ ≤ (c / 2) / c := div_le_div_of_nonneg_right hMρ hc_pos.le
          _ = 1 / 2 := by field_simp [hc_pos.ne'])
      hy hx
  constructor
  · intro z₀ hz₀ v hv
    have hQz0_ne : Q.derivative.eval z₀ ≠ 0 := by
      have := hc_le z₀ hz₀; intro h0; rw [h0, norm_zero] at this; linarith
    let S : ℂ → ℂ := fun z => z - (Q.eval z - v) / Q.derivative.eval z₀
    have hS_lip : ∀ x ∈ closedBall z₀ ρ, ∀ y ∈ closedBall z₀ ρ,
        ‖S x - S y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x hx y hy
      have heq : S x - S y =
          (x - Q.eval x / Q.derivative.eval z₀) - (y - Q.eval y / Q.derivative.eval z₀) := by
        simp only [S]; ring
      rw [heq]; exact hS0_lip z₀ hz₀ x hx y hy
    have hS_maps : ∀ z ∈ closedBall z₀ ρ, S z ∈ closedBall z₀ ρ := by
      intro z hz
      have hz_norm : ‖z - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_closedBall, dist_eq_norm]
      have hSz0 : ‖S z₀ - z₀‖ ≤ ρ / 2 := by
        have h1 : S z₀ - z₀ = -(Q.eval z₀ - v) / Q.derivative.eval z₀ := by simp [S]; ring
        rw [h1, norm_div, norm_neg, norm_sub_rev]
        calc ‖v - Q.eval z₀‖ / ‖Q.derivative.eval z₀‖
            ≤ (c * ρ / 2) / c := div_le_div₀ (by positivity) hv hc_pos (hc_le z₀ hz₀)
          _ = ρ / 2 := by field_simp [hc_pos.ne']
      calc ‖S z - z₀‖ = ‖(S z - S z₀) + (S z₀ - z₀)‖ := by ring_nf
        _ ≤ ‖S z - S z₀‖ + ‖S z₀ - z₀‖ := norm_add_le _ _
        _ ≤ (1 / 2) * ‖z - z₀‖ + ρ / 2 :=
            add_le_add (hS_lip z hz z₀ (mem_closedBall_self hρ_pos.le)) hSz0
        _ ≤ (1 / 2) * ρ + ρ / 2 := by linarith
        _ = ρ := by ring
    let fS : closedBall z₀ ρ → closedBall z₀ ρ := fun z => ⟨S z.1, hS_maps z.1 z.2⟩
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) fS := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      simpa [fS, Subtype.dist_eq, dist_eq_norm] using hS_lip x.1 x.2 y.1 y.2
    have : CompleteSpace (closedBall z₀ ρ) := isClosed_closedBall.completeSpace_coe
    have : Nonempty (closedBall z₀ ρ) := ⟨⟨z₀, mem_closedBall_self hρ_pos.le⟩⟩
    obtain ⟨z, hz_fix, _, _⟩ := hcontr.exists_fixedPoint ⟨z₀, mem_closedBall_self hρ_pos.le⟩ (by simp)
    refine ⟨z.1, ⟨z.2, ?_⟩, ?_⟩
    · have hfix : S z.1 = z.1 := congrArg Subtype.val hz_fix
      simp only [S] at hfix
      have hdiv0 : (Q.eval z.1 - v) / Q.derivative.eval z₀ = 0 := by linear_combination -hfix
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv0).resolve_right hQz0_ne)
    · intro y ⟨hyB, hyQ⟩
      have hfix_y : fS ⟨y, hyB⟩ = ⟨y, hyB⟩ := by ext; simp [fS, S, hyQ]
      exact congrArg Subtype.val ((hcontr.fixedPoint_unique hfix_y).trans (hcontr.fixedPoint_unique hz_fix).symm)
  · intro z₀ hz₀ v₁ v₂ z₁ z₂ hz₁ hQ₁ hz₂ hQ₂
    have hlip := hS0_lip z₀ hz₀ z₁ hz₁ z₂ hz₂
    have hid : z₁ - z₂ = ((z₁ - Q.eval z₁ / Q.derivative.eval z₀) -
        (z₂ - Q.eval z₂ / Q.derivative.eval z₀)) + (v₁ - v₂) / Q.derivative.eval z₀ := by
      rw [hQ₁, hQ₂]; ring
    have htri : ‖z₁ - z₂‖ ≤
        ‖(z₁ - Q.eval z₁ / Q.derivative.eval z₀) - (z₂ - Q.eval z₂ / Q.derivative.eval z₀)‖ +
        ‖v₁ - v₂‖ / ‖Q.derivative.eval z₀‖ := by
      rw [hid, ← norm_div]; exact norm_add_le _ _
    have hdiv_le : ‖v₁ - v₂‖ / ‖Q.derivative.eval z₀‖ ≤ ‖v₁ - v₂‖ / c :=
      div_le_div_of_nonneg_left (norm_nonneg _) hc_pos (hc_le z₀ hz₀)
    have h2 : ‖z₁ - z₂‖ ≤ 2 * (‖v₁ - v₂‖ / c) := by linarith
    linarith [show 2 * (‖v₁ - v₂‖ / c) = (2 / c) * ‖v₁ - v₂‖ by ring]

private lemma radial_extension_step {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hcrit : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {r₀ R2 c ρ η : ℝ} (hr₀ : 1 < r₀) (hc_pos : 0 < c) (hρ_pos : 0 < ρ)
    (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hη_bound : (n : ℝ) * (R2 + 1) ^ (n - 1) * (2 * η) ≤ c * ρ / 8)
    (hc_le : ∀ z : ℂ, r₀ ^ n ≤ ‖Q.eval z‖ → ‖Q.eval z‖ ≤ (R2 + 1) ^ n → c ≤ ‖Q.derivative.eval z‖)
    (hNewton : ∀ z₀ : ℂ, r₀ ^ n ≤ ‖Q.eval z₀‖ → ‖Q.eval z₀‖ ≤ (R2 + 1) ^ n →
      ∀ v : ℂ, ‖v - Q.eval z₀‖ ≤ c * ρ / 2 →
      ∃! z : ℂ, z ∈ closedBall z₀ ρ ∧ Q.eval z = v)
    (hNewton_dist : ∀ z₀ : ℂ, r₀ ^ n ≤ ‖Q.eval z₀‖ → ‖Q.eval z₀‖ ≤ (R2 + 1) ^ n →
      ∀ v₁ v₂ z₁ z₂ : ℂ, z₁ ∈ closedBall z₀ ρ → Q.eval z₁ = v₁ →
      z₂ ∈ closedBall z₀ ρ → Q.eval z₂ = v₂ → ‖z₁ - z₂‖ ≤ (2 / c) * ‖v₁ - v₂‖)
    {tk : ℝ} (htk_gt : r₀ < tk) (htk_le : tk ≤ R2)
    {Φk : ℂ → ℂ} (hΦk_diff : DifferentiableOn ℂ Φk {w : ℂ | tk < ‖w‖})
    (hΦk_Q : ∀ w : ℂ, tk < ‖w‖ → Q.eval (Φk w) = w ^ n) :
    ∃ Φk1 : ℂ → ℂ,
      DifferentiableOn ℂ Φk1 {w : ℂ | max r₀ (tk - η) < ‖w‖} ∧
      (∀ w : ℂ, max r₀ (tk - η) < ‖w‖ → Q.eval (Φk1 w) = w ^ n) ∧
      (∀ w : ℂ, tk < ‖w‖ → Φk1 w = Φk w) := by
  let tk1 : ℝ := max r₀ (tk - η)
  have htk1_ge : r₀ ≤ tk1 := le_max_left _ _
  have htk1_le : tk1 ≤ tk := max_le htk_gt.le (by linarith)
  have htk_sub : tk - tk1 ≤ η := by
    have : tk - η ≤ tk1 := le_max_right _ _
    linarith
  let proj : ℂ → ℂ := fun w => (((tk + η) / ‖w‖ : ℝ) : ℂ) * w
  have hproj_norm : ∀ w : ℂ, w ≠ 0 → ‖proj w‖ = tk + η := by
    intro w hw0
    simp only [proj, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg w)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
  have hpow_diff : ∀ w : ℂ, tk1 < ‖w‖ → ‖w‖ < tk + η → ‖w ^ n - (proj w) ^ n‖ ≤ c * ρ / 8 := by
    intro w hw1 hw2
    have hwpos : 0 < ‖w‖ := by linarith
    have hfactor : w ^ n - (proj w) ^ n = (1 - (((tk + η) / ‖w‖ : ℝ) : ℂ) ^ n) * w ^ n := by
      simp only [proj, mul_pow]; ring
    rw [hfactor, norm_mul, norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hge1 : 1 ≤ (tk + η) / ‖w‖ := (one_le_div hwpos).mpr hw2.le
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hge1)), sub_mul, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero n hwpos.ne'), one_mul]
    have hmvt := (convex_Icc ‖w‖ (tk + η)).norm_image_sub_le_of_norm_deriv_le
      (f := fun t : ℝ => t ^ n) (C := (n : ℝ) * (R2 + 1) ^ (n - 1))
      (fun t _ => (hasDerivAt_pow n t).differentiableAt)
      (fun t ht => by
        rw [(hasDerivAt_pow n t).deriv, Real.norm_eq_abs,
          abs_of_nonneg (by positivity [le_trans hwpos.le ht.1])]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_trans hwpos.le ht.1) (by linarith [ht.2]) (n - 1))
          (Nat.cast_nonneg n))
      (left_mem_Icc.mpr hw2.le) (right_mem_Icc.mpr hw2.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hwpos.le hw2.le n)),
      abs_of_nonneg (sub_nonneg.mpr hw2.le)] at hmvt
    calc (tk + η) ^ n - ‖w‖ ^ n ≤ (n : ℝ) * (R2 + 1) ^ (n - 1) * (tk + η - ‖w‖) := hmvt
      _ ≤ (n : ℝ) * (R2 + 1) ^ (n - 1) * (2 * η) := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          have : 0 < R2 + 1 := by linarith
          positivity
      _ ≤ c * ρ / 8 := hη_bound
  have hproj_K : ∀ w : ℂ, w ≠ 0 →
      r₀ ^ n ≤ ‖Q.eval (Φk (proj w))‖ ∧ ‖Q.eval (Φk (proj w))‖ ≤ (R2 + 1) ^ n := by
    intro w hw0
    have hpn : ‖proj w‖ = tk + η := hproj_norm w hw0
    rw [hΦk_Q (proj w) (by linarith), norm_pow, hpn]
    exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) n,
           pow_le_pow_left₀ (by linarith) (by linarith) n⟩
  let liftCollar : ℂ → ℂ := fun w =>
    if hw : tk1 < ‖w‖ ∧ ‖w‖ < tk + η then
      have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
      have hQproj : Q.eval (Φk (proj w)) = (proj w) ^ n :=
        hΦk_Q (proj w) (by rw [hproj_norm w hw0]; linarith)
      Classical.choose (hNewton (Φk (proj w)) (hproj_K w hw0).1 (hproj_K w hw0).2 (w ^ n)
        (by rw [hQproj]; linarith [hpow_diff w hw.1 hw.2, mul_pos hc_pos hρ_pos])).exists
    else 0
  have hlift_spec : ∀ w : ℂ, tk1 < ‖w‖ → ‖w‖ < tk + η →
      liftCollar w ∈ closedBall (Φk (proj w)) ρ ∧ Q.eval (liftCollar w) = w ^ n := by
    intro w hw1 hw2
    simp only [liftCollar, dif_pos (And.intro hw1 hw2)]
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
    have hQproj : Q.eval (Φk (proj w)) = (proj w) ^ n :=
      hΦk_Q (proj w) (by rw [hproj_norm w hw0]; linarith)
    exact Classical.choose_spec (hNewton (Φk (proj w)) (hproj_K w hw0).1 (hproj_K w hw0).2 (w ^ n)
      (by rw [hQproj]; linarith [hpow_diff w hw1 hw2, mul_pos hc_pos hρ_pos])).exists
  have hoverlap : ∀ w : ℂ, tk < ‖w‖ → ‖w‖ < tk + η → liftCollar w = Φk w := by
    intro w hw1 hw2
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hQproj : Q.eval (Φk (proj w)) = (proj w) ^ n :=
      hΦk_Q (proj w) (by rw [hproj_norm w hw0]; linarith)
    let u : ℂ := w / (‖w‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_ne_zero_iff.mpr hw0]
    have hseg_diff : ∀ t ∈ Icc ‖w‖ (tk + η),
        DifferentiableAt ℂ Φk ((t : ℂ) * u) ∧
        ‖deriv Φk ((t : ℂ) * u)‖ ≤ (n : ℝ) * (R2 + 1) ^ (n - 1) / c := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hwpos ht.1
      have htnorm : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le, hu_norm, mul_one]
      have hgt : tk < ‖(t : ℂ) * u‖ := by linarith [ht.1]
      have hopen : IsOpen {z : ℂ | tk < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hdΦ : DifferentiableAt ℂ Φk ((t : ℂ) * u) :=
        hΦk_diff.differentiableAt (hopen.mem_nhds hgt)
      refine ⟨hdΦ, ?_⟩
      have hcomp_eq : (fun z => Q.eval (Φk z)) =ᶠ[𝓝 ((t : ℂ) * u)] (fun z => z ^ n) := by
        filter_upwards [hopen.mem_nhds hgt] with z hz
        exact hΦk_Q z hz
      have hd1 : HasDerivAt (fun z => Q.eval (Φk z))
          (Q.derivative.eval (Φk ((t : ℂ) * u)) * deriv Φk ((t : ℂ) * u)) ((t : ℂ) * u) :=
        (Q.hasDerivAt _).comp _ hdΦ.hasDerivAt
      have hd2 : HasDerivAt (fun z => Q.eval (Φk z))
          ((n : ℂ) * ((t : ℂ) * u) ^ (n - 1)) ((t : ℂ) * u) :=
        (hasDerivAt_pow n _).congr_of_eventuallyEq hcomp_eq
      have hmul_eq := hd1.unique hd2
      have hQ_lo : r₀ ^ n ≤ ‖Q.eval (Φk ((t : ℂ) * u))‖ := by
        rw [hΦk_Q _ hgt, norm_pow, htnorm]; exact pow_le_pow_left₀ (by linarith) (by linarith [ht.1]) n
      have hQ_hi : ‖Q.eval (Φk ((t : ℂ) * u))‖ ≤ (R2 + 1) ^ n := by
        rw [hΦk_Q _ hgt, norm_pow, htnorm]; exact pow_le_pow_left₀ (by linarith) (by linarith [ht.2]) n
      have hQ'_ge : c ≤ ‖Q.derivative.eval (Φk ((t : ℂ) * u))‖ := hc_le _ hQ_lo hQ_hi
      have hnorm_eq : ‖Q.derivative.eval (Φk ((t : ℂ) * u))‖ * ‖deriv Φk ((t : ℂ) * u)‖ =
          (n : ℝ) * t ^ (n - 1) := by
        rw [← norm_mul, hmul_eq, norm_mul, Complex.norm_natCast, norm_pow, htnorm]
      rw [le_div_iff₀ hc_pos]
      calc ‖deriv Φk ((t : ℂ) * u)‖ * c
          ≤ ‖deriv Φk ((t : ℂ) * u)‖ * ‖Q.derivative.eval (Φk ((t : ℂ) * u))‖ :=
            mul_le_mul_of_nonneg_left hQ'_ge (norm_nonneg _)
        _ = (n : ℝ) * t ^ (n - 1) := by rw [mul_comm, hnorm_eq]
        _ ≤ (n : ℝ) * (R2 + 1) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htpos.le (by linarith [ht.2]) _) (Nat.cast_nonneg n)
    have hdist : ‖Φk w - Φk (proj w)‖ ≤ ρ := by
      have hconv := (convex_Icc ‖w‖ (tk + η)).norm_image_sub_le_of_norm_deriv_le
        (f := fun t : ℝ => Φk ((t : ℂ) * u)) (C := (n : ℝ) * (R2 + 1) ^ (n - 1) / c)
        (fun t ht => by
          have hd := (hseg_diff t ht).1.hasDerivAt
          have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
          exact ((hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).differentiableAt)
        (fun t ht => by
          have hd := (hseg_diff t ht).1.hasDerivAt
          have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
          have hcomp : HasDerivAt (Φk ∘ fun s : ℝ => (s : ℂ) * u)
              ((ContinuousLinearMap.toSpanSingleton ℂ (deriv Φk ((t : ℂ) * u))) u) t :=
            (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
          change ‖deriv (Φk ∘ fun s : ℝ => (s : ℂ) * u) t‖ ≤ _
          rw [hcomp.deriv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul,
            hu_norm, one_mul]
          exact (hseg_diff t ht).2)
        (right_mem_Icc.mpr hw2.le) (left_mem_Icc.mpr hw2.le)
      have hval1 : ((‖w‖ : ℝ) : ℂ) * u = w := by
        simp only [u]; exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hwpos.ne')
      have hval2 : ((tk + η : ℝ) : ℂ) * u = proj w := by
        simp only [u, proj, Complex.ofReal_div]; ring
      rw [hval1, hval2, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)] at hconv
      calc ‖Φk w - Φk (proj w)‖
          ≤ ((n : ℝ) * (R2 + 1) ^ (n - 1) / c) * (tk + η - ‖w‖) := hconv
        _ ≤ ((n : ℝ) * (R2 + 1) ^ (n - 1) / c) * (2 * η) := by
            apply mul_le_mul_of_nonneg_left (by linarith)
            have : 0 < R2 + 1 := by linarith
            positivity
        _ = ((n : ℝ) * (R2 + 1) ^ (n - 1) * (2 * η)) / c := by ring
        _ ≤ (c * ρ / 8) / c := div_le_div_of_nonneg_right hη_bound hc_pos.le
        _ = ρ / 8 := by field_simp [hc_pos.ne']
        _ ≤ ρ := by linarith
    exact (hNewton (Φk (proj w)) (hproj_K w hw0).1 (hproj_K w hw0).2 (w ^ n)
      (by rw [hQproj]; linarith [hpow_diff w (lt_of_le_of_lt htk1_le hw1) hw2, mul_pos hc_pos hρ_pos])).unique
      (hlift_spec w (lt_of_le_of_lt htk1_le hw1) hw2)
      ⟨by rw [mem_closedBall, dist_eq_norm]; exact hdist, hΦk_Q w hw1⟩
  let Φk1 : ℂ → ℂ := fun w => if tk < ‖w‖ then Φk w else liftCollar w
  have hΦk1_eq_lift : ∀ w : ℂ, tk1 < ‖w‖ → ‖w‖ < tk + η → Φk1 w = liftCollar w := by
    intro w hw1 hw2
    simp only [Φk1]
    split_ifs with h
    · exact (hoverlap w h hw2).symm
    · rfl
  have hΦk1_Q : ∀ w : ℂ, tk1 < ‖w‖ → Q.eval (Φk1 w) = w ^ n := by
    intro w hw
    by_cases h : tk < ‖w‖
    · simp only [Φk1, if_pos h]; exact hΦk_Q w h
    · rw [hΦk1_eq_lift w hw (by linarith)]
      exact (hlift_spec w hw (by linarith)).2
  refine ⟨Φk1, ?_, hΦk1_Q, fun w hw => by simp only [Φk1, if_pos hw]⟩
  intro w₀ hw₀
  by_cases hgt : tk < ‖w₀‖
  · have hopen : IsOpen {w : ℂ | tk < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : Φk1 =ᶠ[𝓝 w₀] Φk := by
      filter_upwards [hopen.mem_nhds hgt] with w hw
      simp only [Φk1, if_pos hw]
    exact (hΦk_diff.differentiableAt (hopen.mem_nhds hgt)).congr_of_eventuallyEq hev
      |>.differentiableWithinAt
  · have hw₀_lt : ‖w₀‖ < tk + η := by linarith
    have hw₀_gt : tk1 < ‖w₀‖ := hw₀
    have hw₀0 : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀_gt; linarith
    have hcont : ContinuousAt Φk1 w₀ := by
      let z₀ := Φk (proj w₀)
      have hz₀K := hproj_K w₀ hw₀0
      have hproj_cont : ContinuousAt proj w₀ := by
        unfold proj
        exact ((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw₀0)))).mul
          continuousAt_id
      have hΦk_proj_cont : ContinuousAt (fun w => Φk (proj w)) w₀ := by
        have hopen : IsOpen {z : ℂ | tk < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have hpt : tk < ‖proj w₀‖ := by rw [hproj_norm w₀ hw₀0]; linarith
        exact (hΦk_diff.differentiableAt (hopen.mem_nhds hpt)).continuousAt.comp hproj_cont
      have hnear_ball : ∀ᶠ w in 𝓝 w₀, Φk1 w ∈ closedBall z₀ ρ := by
        have hopen_col : IsOpen {w : ℂ | tk1 < ‖w‖ ∧ ‖w‖ < tk + η} :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        have hnear_z0 : ∀ᶠ w in 𝓝 w₀, ‖Φk (proj w) - z₀‖ < ρ / 2 := by
          have := Metric.tendsto_nhds.mp hΦk_proj_cont.tendsto (ρ / 2) (by linarith)
          filter_upwards [this] with w hw; rwa [dist_eq_norm] at hw
        filter_upwards [hopen_col.mem_nhds ⟨hw₀_gt, hw₀_lt⟩, hnear_z0] with w ⟨hw1, hw2⟩ hdz
        have hw0' : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
        rw [hΦk1_eq_lift w hw1 hw2, mem_closedBall, dist_eq_norm]
        have hsp := hlift_spec w hw1 hw2
        have hQproj : Q.eval (Φk (proj w)) = (proj w) ^ n :=
          hΦk_Q (proj w) (by rw [hproj_norm w hw0']; linarith)
        have hstep_dist : ‖liftCollar w - Φk (proj w)‖ ≤ ρ / 4 := by
          have h1 := hNewton_dist (Φk (proj w)) (hproj_K w hw0').1 (hproj_K w hw0').2
            (w ^ n) ((proj w) ^ n) (liftCollar w) (Φk (proj w)) hsp.1 hsp.2
            (mem_closedBall_self hρ_pos.le) hQproj
          calc ‖liftCollar w - Φk (proj w)‖ ≤ (2 / c) * ‖w ^ n - (proj w) ^ n‖ := h1
            _ ≤ (2 / c) * (c * ρ / 8) :=
                mul_le_mul_of_nonneg_left (hpow_diff w hw1 hw2) (by positivity)
            _ = ρ / 4 := by field_simp [hc_pos.ne']; ring
        calc ‖liftCollar w - z₀‖ = ‖(liftCollar w - Φk (proj w)) + (Φk (proj w) - z₀)‖ := by ring_nf
          _ ≤ ‖liftCollar w - Φk (proj w)‖ + ‖Φk (proj w) - z₀‖ := norm_add_le _ _
          _ ≤ ρ / 4 + ρ / 2 := by linarith
          _ ≤ ρ := by linarith
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hpow_cont : ContinuousAt (fun w : ℂ => w ^ n) w₀ := (continuous_pow n).continuousAt
      have hnear_pow : ∀ᶠ w in 𝓝 w₀, ‖w ^ n - w₀ ^ n‖ < c * ε / 2 := by
        have := Metric.tendsto_nhds.mp hpow_cont.tendsto (c * ε / 2) (by positivity)
        filter_upwards [this] with w hw; rwa [dist_eq_norm] at hw
      have hopen_col : IsOpen {w : ℂ | tk1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hall : ∀ᶠ w in 𝓝 w₀, dist (Φk1 w) (Φk1 w₀) < ε := by
        filter_upwards [hnear_ball, hnear_pow, hopen_col.mem_nhds hw₀_gt] with w hwb hwp hwgt
        rw [dist_eq_norm]
        have h1 := hNewton_dist z₀ hz₀K.1 hz₀K.2 (w ^ n) (w₀ ^ n) (Φk1 w) (Φk1 w₀)
          hwb (hΦk1_Q w hwgt) hnear_ball.self_of_nhds (hΦk1_Q w₀ hw₀_gt)
        calc ‖Φk1 w - Φk1 w₀‖ ≤ (2 / c) * ‖w ^ n - w₀ ^ n‖ := h1
          _ < (2 / c) * (c * ε / 2) := mul_lt_mul_of_pos_left hwp (by positivity)
          _ = ε := by field_simp [hc_pos.ne']
      exact Metric.eventually_nhds_iff.mp hall
    have hQ'_ne : Q.derivative.eval (Φk1 w₀) ≠ 0 := by
      intro h0
      have hle := hcrit (Φk1 w₀) h0
      rw [hΦk1_Q w₀ hw₀_gt, norm_pow] at hle
      have hgt1 : 1 < ‖w₀‖ ^ n := one_lt_pow₀ (by linarith) (by omega)
      linarith
    have hev : ∀ᶠ w in 𝓝 w₀, Q.eval (Φk1 w) = w ^ n := by
      have hopen : IsOpen {w : ℂ | tk1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hw₀_gt] with w hw
      exact hΦk1_Q w hw
    exact (hasDerivAt_of_Q_comp_eq_pow hn hw₀0 hcont hev hQ'_ne).differentiableAt.differentiableWithinAt

private lemma injOn_of_Q_comp_eq_pow {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hcrit : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {r₀ R2 C_inf : ℝ} (hr₀ : 1 < r₀) (_hC_nn : 0 ≤ C_inf)
    {Φ : ℂ → ℂ} (hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | r₀ < ‖w‖})
    (hΦ_Q : ∀ w : ℂ, r₀ < ‖w‖ → Q.eval (Φ w) = w ^ n)
    (hΦ_asymp : ∀ w : ℂ, R2 < ‖w‖ → ‖Φ w - w‖ ≤ C_inf) :
    Set.InjOn Φ {w : ℂ | r₀ < ‖w‖} := by
  intro w₁ hw₁ w₂ hw₂ heq
  change r₀ < ‖w₁‖ at hw₁
  change r₀ < ‖w₂‖ at hw₂
  have hw₁0 : w₁ ≠ 0 := by intro h; rw [h, norm_zero] at hw₁; linarith
  have hpow_eq : w₁ ^ n = w₂ ^ n := by rw [← hΦ_Q w₁ hw₁, ← hΦ_Q w₂ hw₂, heq]
  let ζ : ℂ := w₂ / w₁
  have hζ_pow : ζ ^ n = 1 := by simp only [ζ, div_pow, ← hpow_eq, div_self (pow_ne_zero n hw₁0)]
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ_pow, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_one₀ (norm_nonneg ζ) hlt (by omega : n ≠ 0); linarith
    · have := one_lt_pow₀ hgt (by omega : n ≠ 0); linarith
  have hU_open : IsOpen {w : ℂ | r₀ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hU_preconn : IsPreconnected {w : ℂ | r₀ < ‖w‖} := by
    have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Ioi r₀ ×ˢ Set.univ) = {w : ℂ | r₀ < ‖w‖} := by
      ext w
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨t, θ⟩, ht, rfl⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ht
      · intro hw
        refine ⟨(‖w‖, Complex.arg w), hw, Complex.norm_mul_exp_arg_mul_I w⟩
    rw [← himg]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
      (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))).continuousOn
  let gdiff : ℂ → ℂ := fun w => Φ (ζ * w) - Φ w
  have hgdiff_diff : DifferentiableOn ℂ gdiff {w : ℂ | r₀ < ‖w‖} := by
    intro w hw
    change r₀ < ‖w‖ at hw
    have hζw : r₀ < ‖ζ * w‖ := by rw [norm_mul, hζ_norm, one_mul]; exact hw
    have h1 : DifferentiableAt ℂ (fun u => Φ (ζ * u)) w :=
      (hΦ_diff.differentiableAt (hU_open.mem_nhds hζw)).comp w
        ((differentiableAt_const ζ).mul differentiableAt_id)
    exact (h1.sub (hΦ_diff.differentiableAt (hU_open.mem_nhds hw))).differentiableWithinAt
  have hgdiff_an : AnalyticOnNhd ℂ gdiff {w : ℂ | r₀ < ‖w‖} :=
    hgdiff_diff.analyticOnNhd hU_open
  have hQ'_ne : Q.derivative.eval (Φ w₁) ≠ 0 := by
    intro h0
    have hle := hcrit (Φ w₁) h0
    rw [hΦ_Q w₁ hw₁, norm_pow] at hle
    have hgt1 : 1 < ‖w₁‖ ^ n := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have hloc_inj : ∃ δ > 0, Set.InjOn Q.eval (ball (Φ w₁) δ) := by
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp Q.derivative.continuous.continuousAt
      (‖Q.derivative.eval (Φ w₁)‖ / 2) (by positivity)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    by_contra hne
    have hconv := (convex_ball (Φ w₁) δ).norm_image_sub_le_of_norm_deriv_le
      (f := fun z => Q.eval z - Q.derivative.eval (Φ w₁) * z)
      (C := ‖Q.derivative.eval (Φ w₁)‖ / 2)
      (fun z _ => Q.differentiableAt.sub ((differentiableAt_const _).mul differentiableAt_id))
      (fun z hz => by
        have hd : HasDerivAt (fun u => Q.eval u - Q.derivative.eval (Φ w₁) * u)
            (Q.derivative.eval z - Q.derivative.eval (Φ w₁)) z := by
          have := (Q.hasDerivAt z).sub ((hasDerivAt_id z).const_mul (Q.derivative.eval (Φ w₁)))
          exact this.congr_deriv (by ring)
        rw [hd.deriv]
        have hlt := hclose (by simpa [mem_ball] using hz)
        rw [dist_eq_norm] at hlt
        exact hlt.le)
      hy hx
    simp only [hxy, sub_sub_sub_cancel_left, ← mul_sub, norm_mul] at hconv
    rw [norm_sub_rev] at hconv
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hQ'_pos : 0 < ‖Q.derivative.eval (Φ w₁)‖ := norm_pos_iff.mpr hQ'_ne
    nlinarith
  obtain ⟨δ, hδ, hQ_inj⟩ := hloc_inj
  have hev0 : gdiff =ᶠ[𝓝 w₁] 0 := by
    have hΦ_cont1 : ContinuousAt Φ w₁ := (hΦ_diff.differentiableAt (hU_open.mem_nhds hw₁)).continuousAt
    have hΦ_cont2 : ContinuousAt (fun u => Φ (ζ * u)) w₁ := by
      have hζw₁ : r₀ < ‖ζ * w₁‖ := by rw [norm_mul, hζ_norm, one_mul]; exact hw₁
      exact (hΦ_diff.differentiableAt (hU_open.mem_nhds hζw₁)).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)
    have h1 : ∀ᶠ w in 𝓝 w₁, Φ w ∈ ball (Φ w₁) δ :=
      hΦ_cont1.eventually (Metric.ball_mem_nhds _ hδ)
    have h2 : ∀ᶠ w in 𝓝 w₁, Φ (ζ * w) ∈ ball (Φ w₁) δ := by
      have hζw₁_eq : Φ (ζ * w₁) = Φ w₁ := by simp only [ζ, div_mul_cancel₀ _ hw₁0, heq]
      rw [← hζw₁_eq]
      exact hΦ_cont2.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [h1, h2, hU_open.mem_nhds hw₁] with w hbw1 hbw2 hwU
    change r₀ < ‖w‖ at hwU
    have hζwU : r₀ < ‖ζ * w‖ := by rw [norm_mul, hζ_norm, one_mul]; exact hwU
    have hQeq : Q.eval (Φ (ζ * w)) = Q.eval (Φ w) := by
      rw [hΦ_Q (ζ * w) hζwU, hΦ_Q w hwU, mul_pow, hζ_pow, one_mul]
    have hΦeq : Φ (ζ * w) = Φ w := hQ_inj hbw2 hbw1 hQeq
    simp [gdiff, hΦeq]
  have hall0 : EqOn gdiff 0 {w : ℂ | r₀ < ‖w‖} :=
    hgdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_preconn hw₁ hev0
  have hζ1 : ζ = 1 := by
    by_contra hne
    have hpos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let T : ℝ := max (max (R2 + 1) (r₀ + 1)) (2 * C_inf / ‖ζ - 1‖ + 1)
    have hT_gt : R2 < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hT_r0 : r₀ < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hT_pos : 0 < T := by linarith
    have hT_norm : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT_pos.le]
    have hTU : (T : ℂ) ∈ {w : ℂ | r₀ < ‖w‖} := by rw [Set.mem_ofPred_eq, hT_norm]; exact hT_r0
    have h0 := hall0 hTU
    simp only [gdiff, Pi.zero_apply, sub_eq_zero] at h0
    have hζT_gt : R2 < ‖ζ * (T : ℂ)‖ := by rw [norm_mul, hζ_norm, one_mul, hT_norm]; exact hT_gt
    have hT_gt' : R2 < ‖(T : ℂ)‖ := by rw [hT_norm]; exact hT_gt
    have h1 := hΦ_asymp (ζ * (T : ℂ)) hζT_gt
    have h2 := hΦ_asymp (T : ℂ) hT_gt'
    have h3 : ‖(ζ - 1) * (T : ℂ)‖ ≤ 2 * C_inf := by
      have hid : (ζ - 1) * (T : ℂ) = (Φ (T : ℂ) - (T : ℂ)) - (Φ (ζ * (T : ℂ)) - ζ * (T : ℂ)) := by
        rw [h0]; ring
      rw [hid]
      calc ‖(Φ (T : ℂ) - (T : ℂ)) - (Φ (ζ * (T : ℂ)) - ζ * (T : ℂ))‖
          ≤ ‖Φ (T : ℂ) - (T : ℂ)‖ + ‖Φ (ζ * (T : ℂ)) - ζ * (T : ℂ)‖ := norm_sub_le _ _
        _ ≤ C_inf + C_inf := add_le_add h2 h1
        _ = 2 * C_inf := by ring
    rw [norm_mul, hT_norm] at h3
    have hT_ge : 2 * C_inf / ‖ζ - 1‖ + 1 ≤ T := le_max_right _ _
    have h4 : 2 * C_inf + ‖ζ - 1‖ ≤ ‖ζ - 1‖ * T := by
      have := (div_le_iff₀ hpos).mp (show 2 * C_inf / ‖ζ - 1‖ ≤ T - 1 by linarith)
      linarith
    linarith
  exact ((div_eq_one_iff_eq hw₁0).mp hζ1).symm

private lemma exists_exterior_conformal_map {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) (hcrit : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {r₀ : ℝ} (hr₀ : 1 < r₀) :
    ∃ (Φ : ℂ → ℂ) (R_big : ℝ),
      2 * R0 n Q ≤ R_big ∧ r₀ + 1 ≤ R_big ∧
      DifferentiableOn ℂ Φ {w : ℂ | r₀ < ‖w‖} ∧
      (∀ w : ℂ, r₀ < ‖w‖ → Q.eval (Φ w) = w ^ n) ∧
      Set.InjOn Φ {w : ℂ | r₀ < ‖w‖} ∧
      (∀ z : ℂ, R_big ≤ ‖z‖ → Φ (psi n Q z) = z) ∧
      (∀ w : ℂ, R_big ≤ ‖w‖ → ‖deriv Φ w - 1‖ ≤ 1 / 2) ∧
      Tendsto (fun w => deriv Φ w) (comap norm atTop) (𝓝 1) := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  obtain ⟨R1, hR1_a, hR1_b, hR1_d⟩ := exists_R1 hn hQ hdQ
  have hR1_pos : 0 < R1 := by linarith
  let Phi_inf : ℂ → ℂ := fun w =>
    if hw : 2 * R1 ≤ ‖w‖ then
      Classical.choose (exists_unique_psi_eq hn hQ hdQ hR1_a hR1_b hR1_d hw).exists
    else 0
  have hPhi_inf_spec : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ →
      Phi_inf w ∈ closedBall w (R1 / 2) ∧ psi n Q (Phi_inf w) = w := by
    intro w hw; simp only [Phi_inf, dif_pos hw]
    exact Classical.choose_spec (exists_unique_psi_eq hn hQ hdQ hR1_a hR1_b hR1_d hw).exists
  have hPhi_inf_tight : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → ‖Phi_inf w - w‖ ≤ R1 / 4 := by
    intro w hw
    have hspec := hPhi_inf_spec w hw
    have hge : 2 * R0 n Q ≤ ‖Phi_inf w‖ := by
      have h1 := norm_sub_norm_le w (Phi_inf w); rw [norm_sub_rev] at h1
      have h2 : ‖Phi_inf w - w‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hspec.1
      linarith
    have h3 : ‖psi n Q (Phi_inf w) - Phi_inf w‖ ≤ 4 * (R0 n Q - 2) := psi_sub_id_le hn hQ hdQ hge
    rw [hspec.2, norm_sub_rev] at h3
    linarith
  have hPhi_inf_Q : ∀ w : ℂ, 2 * R1 ≤ ‖w‖ → Q.eval (Phi_inf w) = w ^ n := by
    intro w hw
    have hspec := hPhi_inf_spec w hw
    have hge : R0 n Q - 1 < ‖Phi_inf w‖ := by
      have h1 := norm_sub_norm_le w (Phi_inf w); rw [norm_sub_rev] at h1
      linarith [hPhi_inf_tight w hw]
    rw [← psi_pow_n (by omega) hQ hdQ hge, hspec.2]
  have hPhi_inf_left : ∀ z : ℂ, 3 * R1 ≤ ‖z‖ → Phi_inf (psi n Q z) = z := by
    intro z hz
    have hsub : ‖psi n Q z - z‖ ≤ R1 / 8 := by
      calc ‖psi n Q z - z‖ ≤ 4 * (R0 n Q - 2) := psi_sub_id_le hn hQ hdQ (by linarith)
        _ ≤ R1 / 8 := by linarith
    have hpsi_ge : 2 * R1 ≤ ‖psi n Q z‖ := by
      have h1 := norm_sub_norm_le z (psi n Q z); rw [norm_sub_rev] at h1; linarith
    exact ((exists_unique_psi_eq hn hQ hdQ hR1_a hR1_b hR1_d hpsi_ge).unique
      ⟨by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith, rfl⟩
      (hPhi_inf_spec (psi n Q z) hpsi_ge)).symm
  have hPhi_inf_diff : DifferentiableOn ℂ Phi_inf {w : ℂ | 2 * R1 < ‖w‖} := by
    intro w₀ hw₀
    change 2 * R1 < ‖w₀‖ at hw₀
    have hcont : ContinuousAt Phi_inf w₀ := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (min (‖w₀‖ - 2 * R1) (R1 / 4)) (ε / 2), by positivity, ?_⟩
      intro w hw
      rw [dist_eq_norm] at hw ⊢
      have hw_ge : 2 * R1 ≤ ‖w‖ := by
        have h1 := norm_sub_norm_le w₀ w; rw [norm_sub_rev] at h1
        have h2 : ‖w - w₀‖ < ‖w₀‖ - 2 * R1 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
        linarith
      have hz_in : Phi_inf w ∈ closedBall w₀ (R1 / 2) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hPhi_inf_tight w hw_ge
        have h2 : ‖w - w₀‖ < R1 / 4 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
        calc ‖Phi_inf w - w₀‖ = ‖(Phi_inf w - w) + (w - w₀)‖ := by ring_nf
          _ ≤ ‖Phi_inf w - w‖ + ‖w - w₀‖ := norm_add_le _ _
          _ ≤ R1 / 2 := by linarith
      have hlip_T := (convex_closedBall w₀ (R1 / 2)).norm_image_sub_le_of_norm_deriv_le
        (f := fun z => z - psi n Q z) (C := 1 / 2)
        (fun z hz => by
          have hz_norm : ‖z - w₀‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
          have h1 := norm_sub_norm_le w₀ z; rw [norm_sub_rev] at h1
          exact differentiableAt_id.sub (differentiableAt_psi (by omega) hQ hdQ (by linarith)))
        (fun z hz => by
          have hz_norm : ‖z - w₀‖ ≤ R1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
          have h1 := norm_sub_norm_le w₀ z; rw [norm_sub_rev] at h1
          have hd : HasDerivAt (fun u => u - psi n Q u) (1 - deriv (psi n Q) z) z :=
            (hasDerivAt_id z).sub (differentiableAt_psi (by omega) hQ hdQ (by linarith)).hasDerivAt
          rw [hd.deriv, norm_sub_rev]
          exact hR1_d z (by linarith))
        (hPhi_inf_spec w₀ hw₀.le).1 hz_in
      rw [(hPhi_inf_spec w hw_ge).2, (hPhi_inf_spec w₀ hw₀.le).2] at hlip_T
      have htri : ‖Phi_inf w - Phi_inf w₀‖ - ‖w - w₀‖ ≤
          ‖(Phi_inf w - w) - (Phi_inf w₀ - w₀)‖ := by
        have h := norm_sub_norm_le (Phi_inf w - Phi_inf w₀) (w - w₀)
        have heq : (Phi_inf w - Phi_inf w₀) - (w - w₀) = (Phi_inf w - w) - (Phi_inf w₀ - w₀) := by ring
        rwa [heq] at h
      have hlt : ‖w - w₀‖ < ε / 2 := lt_of_lt_of_le hw (min_le_right _ _)
      linarith
    have hQ'_ne : Q.derivative.eval (Phi_inf w₀) ≠ 0 := by
      intro h0
      have hle := hcrit (Phi_inf w₀) h0
      rw [hPhi_inf_Q w₀ hw₀.le, norm_pow] at hle
      have h1 : 1 < ‖w₀‖ ^ n := one_lt_pow₀ (by linarith) (by omega)
      linarith
    have hev : ∀ᶠ w in 𝓝 w₀, Q.eval (Phi_inf w) = w ^ n := by
      have hopen : IsOpen {w : ℂ | 2 * R1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hw₀] with w hw
      exact hPhi_inf_Q w hw.le
    exact (hasDerivAt_of_Q_comp_eq_pow hn (by intro h; rw [h, norm_zero] at hw₀; linarith)
      hcont hev hQ'_ne).differentiableAt.differentiableWithinAt
  -- Compactness + Newton parameters on K
  let R2 : ℝ := max (2 * R1 + 1) (r₀ + 1)
  have hR2_gt : 2 * R1 < R2 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR2_r0 : r₀ < R2 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let K : Set ℂ := {z : ℂ | r₀ ^ n ≤ ‖Q.eval z‖ ∧ ‖Q.eval z‖ ≤ (R2 + 1) ^ n}
  have hK_compact : IsCompact K := compact_preimage_annulus hn hQ hdQ (by positivity)
  have hK_nonempty : K.Nonempty := by
    refine ⟨Phi_inf (R2 : ℂ), ?_⟩
    have hnorm : ‖(R2 : ℂ)‖ = R2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp only [K, Set.mem_ofPred_eq, hPhi_inf_Q _ (by linarith), norm_pow, hnorm]
    exact ⟨pow_le_pow_left₀ (by linarith) hR2_r0.le n, pow_le_pow_left₀ (by linarith) (by linarith) n⟩
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
    hK_compact.exists_isMinOn hK_nonempty Q.derivative.continuous.norm.continuousOn
  let c : ℝ := ‖Q.derivative.eval z_min‖
  have hc_pos : 0 < c := by
    rw [norm_pos_iff]; intro h0
    have hle := hcrit z_min h0
    have hgt : 1 < r₀ ^ n := one_lt_pow₀ hr₀ (by omega)
    linarith [hz_min_mem.1]
  have hc_le : ∀ z ∈ K, c ≤ ‖Q.derivative.eval z‖ := fun z hz => hz_min_le hz
  obtain ⟨B_K, hB_K⟩ := hK_compact.isBounded.subset_closedBall (0 : ℂ)
  let BK : ℝ := max B_K 0
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) (BK + 1)).exists_bound_of_continuousOn
    Q.derivative.derivative.continuous.continuousOn
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ρ : ℝ := min 1 (c / (2 * M))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos hc_pos (by linarith))
  have hMρ : M * ρ ≤ c / 2 := by
    have := (le_div_iff₀ (by linarith : 0 < 2 * M)).mp (min_le_right 1 (c / (2 * M)))
    linarith
  have hM_le_K : ∀ z₀ ∈ K, ∀ z ∈ closedBall z₀ ρ, ‖Q.derivative.derivative.eval z‖ ≤ M := by
    intro z₀ hz₀ z hz
    have hz_norm : ‖z - z₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hz0_norm : ‖z₀‖ ≤ BK := le_trans (by simpa [mem_closedBall, dist_zero_right] using hB_K hz₀) (le_max_left _ _)
    have hu_norm : ‖z‖ ≤ BK + 1 := by
      have h1 := norm_add_le (z - z₀) z₀; simp only [sub_add_cancel] at h1
      linarith [min_le_left 1 (c / (2 * M))]
    exact le_trans (hM0 z (by rw [mem_closedBall, dist_zero_right]; exact hu_norm)) (le_max_left _ _)
  obtain ⟨hNewton, hNewton_dist⟩ := newton_contraction_on_compact hc_pos hM_pos hρ_pos hMρ hc_le hM_le_K
  let η : ℝ := min (1 / 2) (c * ρ / (16 * (n : ℝ) * (R2 + 1) ^ (n - 1)))
  have hη_pos : 0 < η := by
    refine lt_min (by norm_num) (div_pos (mul_pos hc_pos hρ_pos) ?_)
    have : 0 < R2 + 1 := by linarith
    positivity
  have hη_bound : (n : ℝ) * (R2 + 1) ^ (n - 1) * (2 * η) ≤ c * ρ / 8 := by
    have hden_pos : 0 < 16 * (n : ℝ) * (R2 + 1) ^ (n - 1) := by
      have : 0 < R2 + 1 := by linarith
      positivity
    have := (le_div_iff₀ hden_pos).mp (min_le_right (1 / 2) (c * ρ / (16 * (n : ℝ) * (R2 + 1) ^ (n - 1))))
    linarith
  have hind : ∀ k : ℕ, ∃ Φk : ℂ → ℂ,
      DifferentiableOn ℂ Φk {w : ℂ | max r₀ (R2 - (k : ℝ) * η) < ‖w‖} ∧
      (∀ w : ℂ, max r₀ (R2 - (k : ℝ) * η) < ‖w‖ → Q.eval (Φk w) = w ^ n) ∧
      (∀ w : ℂ, R2 < ‖w‖ → Φk w = Phi_inf w) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Phi_inf, ?_, ?_, fun _ _ => rfl⟩
      · simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hR2_r0.le]
        exact hPhi_inf_diff.mono fun w hw => lt_trans hR2_gt hw
      · intro w hw
        simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hR2_r0.le] at hw
        exact hPhi_inf_Q w (lt_trans hR2_gt hw).le
    | succ k ih =>
      obtain ⟨Φk, hΦk_diff, hΦk_Q, hΦk_inf⟩ := ih
      let tk : ℝ := max r₀ (R2 - (k : ℝ) * η)
      by_cases hdone : tk ≤ r₀
      · have htk_eq : max r₀ (R2 - ((k + 1 : ℕ) : ℝ) * η) = max r₀ (R2 - (k : ℝ) * η) := by
          have h1 : R2 - ((k + 1 : ℕ) : ℝ) * η ≤ r₀ := by
            have : R2 - (k : ℝ) * η ≤ r₀ := le_trans (le_max_right _ _) hdone
            push_cast; linarith
          have h2 : max r₀ (R2 - (k : ℝ) * η) = r₀ := le_antisymm hdone (le_max_left _ _)
          rw [max_eq_left h1, h2]
        refine ⟨Φk, ?_, ?_, hΦk_inf⟩
        · simpa only [htk_eq] using hΦk_diff
        · intro w hw; rw [htk_eq] at hw; exact hΦk_Q w hw
      · have htk_gt : r₀ < tk := lt_of_not_ge hdone
        have htk_le : tk ≤ R2 := max_le hR2_r0.le (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hη_pos])
        have htk_val : tk = R2 - (k : ℝ) * η := by
          rcases le_total r₀ (R2 - (k : ℝ) * η) with h | h
          · exact max_eq_right h
          · exfalso; linarith [max_eq_left h]
        have hstep_eq : max r₀ (tk - η) = max r₀ (R2 - ((k + 1 : ℕ) : ℝ) * η) := by
          rw [htk_val]; push_cast; ring_nf
        obtain ⟨Φk1, h1, h2, h3⟩ := radial_extension_step hn hcrit hr₀ hc_pos hρ_pos hη_pos
          (min_le_left _ _) hη_bound (fun z ha hb => hc_le z ⟨ha, hb⟩)
          (fun z₀ ha hb => hNewton z₀ ⟨ha, hb⟩) (fun z₀ ha hb => hNewton_dist z₀ ⟨ha, hb⟩)
          htk_gt htk_le hΦk_diff hΦk_Q
        refine ⟨Φk1, ?_, ?_, fun w hw => by rw [h3 w (lt_of_le_of_lt htk_le hw), hΦk_inf w hw]⟩
        · simpa only [← hstep_eq] using h1
        · intro w hw; rw [← hstep_eq] at hw; exact h2 w hw
  obtain ⟨N, hN⟩ := exists_nat_gt ((R2 - r₀) / η)
  have hNR : max r₀ (R2 - (N : ℝ) * η) = r₀ := by
    apply max_eq_left; have := (div_lt_iff₀ hη_pos).mp hN; linarith
  obtain ⟨Φ, hΦ_diff, hΦ_Q, hΦ_inf⟩ := hind N
  rw [hNR] at hΦ_diff hΦ_Q
  have hΦ_inj : Set.InjOn Φ {w : ℂ | r₀ < ‖w‖} :=
    injOn_of_Q_comp_eq_pow hn hcrit (C_inf := R1 / 4) hr₀ (by linarith) hΦ_diff hΦ_Q
      (fun w hw => by rw [hΦ_inf w hw]; exact hPhi_inf_tight w (lt_trans hR2_gt hw).le)
  -- Asymptotic derivative deriv Φ w → 1 as ‖w‖ → ∞
  have hderiv_tend : Tendsto (fun w => deriv Φ w) (comap norm atTop) (𝓝 1) := by
    have hPhi_norm_tend : Tendsto (fun w => ‖Φ w‖) (comap norm atTop) atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      rw [Filter.eventually_comap]
      filter_upwards [Filter.eventually_ge_atTop (max (R2 + 1) (M + R1 / 4))] with r hr w hwr
      rw [← hwr] at hr
      have hwR2 : R2 < ‖w‖ := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hr)
      rw [hΦ_inf w hwR2]
      have h1 := norm_sub_norm_le w (Phi_inf w); rw [norm_sub_rev] at h1
      have h2 := hPhi_inf_tight w (lt_trans hR2_gt hwR2).le
      have h3 := le_trans (le_max_right _ _) hr
      linarith
    have hinv_tend : Tendsto (fun w => (deriv (psi n Q) (Φ w))⁻¹) (comap norm atTop) (𝓝 1) := by
      have h := ((tendsto_deriv_psi hn hQ hdQ).comp (tendsto_comap_iff.mpr hPhi_norm_tend)).inv₀ one_ne_zero
      simpa only [Function.comp_def, inv_one] using h
    refine hinv_tend.congr' ?_
    change ∀ᶠ w in comap norm atTop, _
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_gt_atTop (R2 + 1)] with r hr w hwr
    rw [← hwr] at hr
    have hwR2 : R2 < ‖w‖ := by linarith
    have hopen : IsOpen {u : ℂ | R2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hcomp_eq : (fun u => psi n Q (Φ u)) =ᶠ[𝓝 w] id := by
      filter_upwards [hopen.mem_nhds hwR2] with u hu
      rw [hΦ_inf u hu]
      exact (hPhi_inf_spec u (lt_trans hR2_gt hu).le).2
    have hΦ_ge : R0 n Q - 1 < ‖Φ w‖ := by
      rw [hΦ_inf w hwR2]
      have h1 := norm_sub_norm_le w (Phi_inf w); rw [norm_sub_rev] at h1
      linarith [hPhi_inf_tight w (lt_trans hR2_gt hwR2).le]
    have hd_psi : HasDerivAt (psi n Q) (deriv (psi n Q) (Φ w)) (Φ w) :=
      (differentiableAt_psi (by omega) hQ hdQ hΦ_ge).hasDerivAt
    have hd_Φ : HasDerivAt Φ (deriv Φ w) w :=
      (hΦ_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (lt_trans hR2_r0 hwR2))).hasDerivAt
    have hmul1 : deriv (psi n Q) (Φ w) * deriv Φ w = 1 :=
      (hd_psi.comp w hd_Φ).unique ((hasDerivAt_id w).congr_of_eventuallyEq hcomp_eq)
    exact (eq_inv_of_mul_eq_one_right hmul1).symm
  have hev_half : ∀ᶠ w in comap norm atTop, ‖deriv Φ w - 1‖ < 1 / 2 := by
    have := (Metric.tendsto_nhds.mp hderiv_tend) (1 / 2) (by norm_num)
    filter_upwards [this] with w hw; rwa [dist_eq_norm] at hw
  rw [Filter.eventually_comap] at hev_half
  obtain ⟨M_d, hM_d⟩ := Filter.eventually_atTop.mp hev_half
  let R_big : ℝ := max (max (3 * R1) (R2 + R1 + 1)) M_d
  refine ⟨Φ, R_big, ?_, ?_, hΦ_diff, hΦ_Q, hΦ_inj, ?_, ?_, hderiv_tend⟩
  · exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
  · intro z hz
    have hz3 : 3 * R1 ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    have hzR2 : R2 + R1 + 1 ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have hpsi_gt : R2 < ‖psi n Q z‖ := by
      have h1 := norm_sub_norm_le z (psi n Q z); rw [norm_sub_rev] at h1
      have h2 := psi_sub_id_le hn hQ hdQ (z := z) (by linarith [hR1_a, hR1_pos, hz3])
      linarith [hR1_b, hzR2]
    rw [hΦ_inf _ hpsi_gt]
    exact hPhi_inf_left z hz3
  · intro w hw
    exact (hM_d ‖w‖ (le_trans (le_max_right _ _) hw) w rfl).le

/- ### Section 3: Holomorphic square-root g of deriv Φ on {r₀ < ‖w‖} -/

private lemma exists_sqrt_deriv {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    {r₀ R_big : ℝ} (hr₀ : 1 < r₀) (hR_big : r₀ + 1 ≤ R_big)
    {Φ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | r₀ < ‖w‖})
    (hΦ_Q : ∀ w : ℂ, r₀ < ‖w‖ → Q.eval (Φ w) = w ^ n)
    (hΦ_d_half : ∀ w : ℂ, R_big ≤ ‖w‖ → ‖deriv Φ w - 1‖ ≤ 1 / 2)
    (hΦ_d_tend : Tendsto (fun w => deriv Φ w) (comap norm atTop) (𝓝 1)) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g {w : ℂ | r₀ < ‖w‖} ∧
      (∀ w : ℂ, r₀ < ‖w‖ → g w ^ 2 = deriv Φ w) ∧
      (∀ w : ℂ, R_big ≤ ‖w‖ → g w = Complex.exp (Complex.log (deriv Φ w) / 2)) ∧
      Tendsto g (comap norm atTop) (𝓝 1) := by
  let U : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hΦ'_diff : DifferentiableOn ℂ (deriv Φ) U := hΦ_diff.deriv hU_open
  have hΦ''_diff : DifferentiableOn ℂ (deriv (deriv Φ)) U := hΦ'_diff.deriv hU_open
  have hΦ'_ne : ∀ w ∈ U, deriv Φ w ≠ 0 := by
    intro w hw h0
    have hw_gt : r₀ < ‖w‖ := hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_gt; linarith
    have hcomp_eq : (fun z => Q.eval (Φ z)) =ᶠ[𝓝 w] (fun z => z ^ n) := by
      filter_upwards [hU_open.mem_nhds hw] with z hz
      exact hΦ_Q z hz
    have hd1 : HasDerivAt (fun z => Q.eval (Φ z))
        (Q.derivative.eval (Φ w) * deriv Φ w) w :=
      (Q.hasDerivAt _).comp w (hΦ_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hd2 : HasDerivAt (fun z => Q.eval (Φ z)) ((n : ℂ) * w ^ (n - 1)) w :=
      (hasDerivAt_pow n w).congr_of_eventuallyEq hcomp_eq
    have heq := hd1.unique hd2
    rw [h0, mul_zero] at heq
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw0) heq.symm
  let u : ℂ → ℂ := fun w => w / (‖w‖ : ℂ)
  let F : ℂ → ℝ → ℂ := fun w t =>
    (deriv (deriv Φ) ((t : ℂ) * u w) / deriv Φ ((t : ℂ) * u w)) * u w
  let L : ℂ → ℂ := fun w =>
    Complex.log (deriv Φ ((R_big : ℂ) * u w)) + ∫ t in R_big..‖w‖, F w t
  have hu_norm : ∀ w : ℂ, w ≠ 0 → ‖u w‖ = 1 := by
    intro w hw0; simp [u, norm_ne_zero_iff.mpr hw0]
  have htu_mem : ∀ w ∈ U, ∀ t : ℝ, r₀ < t → (t : ℂ) * u w ∈ U := by
    intro w hw t ht
    have hw_gt : r₀ < ‖w‖ := hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_gt; linarith
    show r₀ < ‖(t : ℂ) * u w‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm w hw0, mul_one]
    exact ht
  have hF_cont_t : ∀ w ∈ U, ContinuousOn (fun t : ℝ => F w t) (Ioi r₀) := by
    intro w hw
    have hmap : ContinuousOn (fun t : ℝ => (t : ℂ) * u w) (Ioi r₀) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have h1 : ContinuousOn (fun t : ℝ => deriv (deriv Φ) ((t : ℂ) * u w)) (Ioi r₀) :=
      hΦ''_diff.continuousOn.comp hmap (fun t ht => htu_mem w hw t ht)
    have h2 : ContinuousOn (fun t : ℝ => deriv Φ ((t : ℂ) * u w)) (Ioi r₀) :=
      hΦ'_diff.continuousOn.comp hmap (fun t ht => htu_mem w hw t ht)
    exact (h1.div h2 (fun t ht => hΦ'_ne _ (htu_mem w hw t ht))).mul continuousOn_const
  have hL_exp : ∀ w ∈ U, Complex.exp (L w) = deriv Φ w := by
    intro w hw
    have hw_gt : r₀ < ‖w‖ := hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_gt; linarith
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u₀ : ℂ := u w
    let Lray : ℝ → ℂ := fun t =>
      Complex.log (deriv Φ ((R_big : ℂ) * u₀)) + ∫ s in R_big..t, F w s
    let h : ℝ → ℂ := fun t => deriv Φ ((t : ℂ) * u₀) * Complex.exp (-Lray t)
    have hderiv_h : ∀ t ∈ Ioi r₀, HasDerivAt h 0 t := by
      intro t ht
      have ht_gt : r₀ < t := ht
      have hmem : (t : ℂ) * u₀ ∈ U := htu_mem w hw t ht_gt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u₀) u₀ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u₀
      have hdΦ' : HasDerivAt (fun s : ℝ => deriv Φ ((s : ℂ) * u₀))
          (deriv (deriv Φ) ((t : ℂ) * u₀) * u₀) t := by
        have hd := (hΦ'_diff.differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
        have hcomp := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        exact hcomp.congr_deriv (by
          change (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv Φ) ((t : ℂ) * u₀))) u₀ = _
          simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
      have hint_int : IntervalIntegrable (fun s : ℝ => F w s) volume R_big t :=
        ((hF_cont_t w hw).mono (fun s hs => lt_of_lt_of_le (lt_min (by linarith) ht_gt) hs.1)).intervalIntegrable
      have hF_sc : ContinuousAt (fun s : ℝ => F w s) t :=
        (hF_cont_t w hw).continuousAt (isOpen_Ioi.mem_nhds ht)
      have hF_sm : StronglyMeasurableAtFilter (fun s : ℝ => F w s) (𝓝 t) volume :=
        (hF_cont_t w hw).stronglyMeasurableAtFilter isOpen_Ioi t ht
      have hdLray : HasDerivAt Lray (F w t) t := by
        have := intervalIntegral.integral_hasDerivAt_right hint_int hF_sm hF_sc
        exact this.const_add (Complex.log (deriv Φ ((R_big : ℂ) * u₀)))
      have hdexp : HasDerivAt (fun s : ℝ => Complex.exp (-Lray s))
          (Complex.exp (-Lray t) * (-F w t)) t :=
        (Complex.hasDerivAt_exp (-Lray t)).comp t hdLray.neg
      refine (hdΦ'.mul hdexp).congr_deriv ?_
      have hne : deriv Φ ((t : ℂ) * u w) ≠ 0 := hΦ'_ne _ hmem
      simp only [F]
      change deriv (deriv Φ) ((t : ℂ) * u w) * u w * Complex.exp (-Lray t) +
        deriv Φ ((t : ℂ) * u w) * (Complex.exp (-Lray t) * -(deriv (deriv Φ) ((t : ℂ) * u w) / deriv Φ ((t : ℂ) * u w) * u w)) = 0
      field_simp [hne]
      ring
    have hconst : h ‖w‖ = h R_big :=
      eq_of_hasDerivAt_zero_on_convex (convex_Ioi r₀) hderiv_h hw_gt (show r₀ < R_big by linarith)
    have hRbig_val : h R_big = 1 := by
      simp only [h, Lray, intervalIntegral.integral_same, add_zero, Complex.exp_neg]
      have hmem : (R_big : ℂ) * u₀ ∈ U := htu_mem w hw R_big (by linarith)
      rw [Complex.exp_log (hΦ'_ne _ hmem)]
      exact mul_inv_cancel₀ (hΦ'_ne _ hmem)
    have hw_val : ((‖w‖ : ℝ) : ℂ) * u₀ = w := by
      simp only [u₀, u]; exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hwpos.ne')
    have hmul1 : deriv Φ w * (Complex.exp (L w))⁻¹ = 1 := by
      have h1 : h ‖w‖ = 1 := hconst.trans hRbig_val
      simpa only [h, Lray, L, u₀, hw_val, Complex.exp_neg] using h1
    have hinv_eq : (Complex.exp (L w))⁻¹ = (deriv Φ w)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul1
    exact inv_injective hinv_eq
  have hL_cont : ContinuousOn L U := by
    intro w₀ hw₀
    have hw₀_gt : r₀ < ‖w₀‖ := hw₀
    have hw₀0 : w₀ ≠ 0 := by intro h; rw [h, norm_zero] at hw₀_gt; linarith
    have hu_cont : ContinuousAt u w₀ :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw₀0))
    have hlog_cont : ContinuousAt (fun w => Complex.log (deriv Φ ((R_big : ℂ) * u w))) w₀ := by
      have hpt : (R_big : ℂ) * u w₀ ∈ U := htu_mem w₀ hw₀ R_big (by linarith)
      have hnorm_R : ‖(R_big : ℂ) * u w₀‖ = R_big := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu_norm w₀ hw₀0, mul_one]
      have hslit : deriv Φ ((R_big : ℂ) * u w₀) ∈ Complex.slitPlane :=
        mem_slitPlane_of_norm_sub_one_lt_one (lt_of_le_of_lt (hΦ_d_half _ hnorm_R.ge) (by norm_num))
      have h1 : ContinuousAt (fun w => (R_big : ℂ) * u w) w₀ := hu_cont.const_mul (R_big : ℂ)
      have h2 : ContinuousAt (fun z => deriv Φ z) ((R_big : ℂ) * u w₀) :=
        (hΦ'_diff.differentiableAt (hU_open.mem_nhds hpt)).continuousAt
      have h3 : ContinuousAt Complex.log (deriv Φ ((R_big : ℂ) * u w₀)) :=
        ((hasDerivAt_id _).clog hslit).continuousAt
      exact ContinuousAt.comp (g := Complex.log) (f := fun w => deriv Φ ((R_big : ℂ) * u w)) h3
        (ContinuousAt.comp (g := deriv Φ) (f := fun w => (R_big : ℂ) * u w) h2 h1)
    have hint_cont : ContinuousAt (fun w => ∫ t in R_big..‖w‖, F w t) w₀ := by
      let δ : ℝ := (‖w₀‖ - r₀) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let a : ℝ := min R_big (‖w₀‖ - δ)
      let b : ℝ := max R_big (‖w₀‖ + δ)
      have ha_gt : r₀ < a := lt_min (by linarith) (by dsimp [δ]; linarith)
      let P : Set (ℂ × ℝ) := closedBall w₀ (δ / 2) ×ˢ Icc a b
      have hP_comp : IsCompact P := (isCompact_closedBall w₀ (δ / 2)).prod isCompact_Icc
      have hP_in_U : ∀ p ∈ P, p.1 ∈ U ∧ (p.2 : ℂ) * u p.1 ∈ U := by
        intro p hp
        have hp1 : ‖p.1 - w₀‖ ≤ δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hp.1
        have hnorm_p1 : r₀ < ‖p.1‖ := by
          have h1 := norm_sub_norm_le w₀ p.1; rw [norm_sub_rev] at h1
          dsimp [δ] at *; linarith
        exact ⟨hnorm_p1, htu_mem p.1 hnorm_p1 p.2 (lt_of_lt_of_le ha_gt hp.2.1)⟩
      have hF_joint : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) P := by
        have hu_p : ContinuousOn (fun p : ℂ × ℝ => u p.1) P := by
          refine continuousOn_fst.div
            (Complex.continuous_ofReal.comp continuous_norm |>.comp continuous_fst).continuousOn
            (fun p hp => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ?_))
          intro h0; have hgt : r₀ < ‖p.1‖ := (hP_in_U p hp).1; rw [h0, norm_zero] at hgt; linarith
        have hmap_p : ContinuousOn (fun p : ℂ × ℝ => (p.2 : ℂ) * u p.1) P :=
          (Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul hu_p
        have h1 : ContinuousOn (fun p : ℂ × ℝ => deriv (deriv Φ) ((p.2 : ℂ) * u p.1)) P :=
          hΦ''_diff.continuousOn.comp hmap_p (fun p hp => (hP_in_U p hp).2)
        have h2 : ContinuousOn (fun p : ℂ × ℝ => deriv Φ ((p.2 : ℂ) * u p.1)) P :=
          hΦ'_diff.continuousOn.comp hmap_p (fun p hp => (hP_in_U p hp).2)
        exact (h1.div h2 (fun p hp => hΦ'_ne _ (hP_in_U p hp).2)).mul hu_p
      obtain ⟨C0, hC0⟩ := hP_comp.exists_bound_of_continuousOn hF_joint
      let C : ℝ := max C0 1
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hF_unif := hP_comp.uniformContinuousOn_of_continuous hF_joint
      rw [Metric.continuousAt_iff]
      intro ε hε
      let Llen : ℝ := |‖w₀‖ - R_big| + 1
      have hLlen_pos : 0 < Llen := by positivity
      obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hF_unif (ε / (2 * Llen)) (by positivity)
      refine ⟨min (min (δ / 2) δ₁) (ε / (2 * C)), by positivity, ?_⟩
      intro w hw
      rw [dist_eq_norm] at hw ⊢
      have hw_ball : w ∈ closedBall w₀ (δ / 2) := by
        rw [mem_closedBall, dist_eq_norm]
        exact le_trans hw.le (le_trans (min_le_left _ _) (min_le_left _ _))
      have hwU : w ∈ U := (hP_in_U (w, R_big) ⟨hw_ball, ⟨min_le_left _ _, le_max_left _ _⟩⟩).1
      have hw_gt : r₀ < ‖w‖ := hwU
      have hnorm_diff : |‖w‖ - ‖w₀‖| < δ := by
        have h1 : |‖w‖ - ‖w₀‖| ≤ ‖w - w₀‖ := abs_norm_sub_norm_le w w₀
        have h2 : ‖w - w₀‖ < δ / 2 := lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_left _ _))
        linarith
      have hint1 : IntervalIntegrable (fun t => F w t) volume R_big ‖w₀‖ :=
        ((hF_cont_t w hwU).mono (fun t ht => lt_of_lt_of_le (lt_min (by linarith) hw₀_gt) ht.1)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t => F w t) volume ‖w₀‖ ‖w‖ :=
        ((hF_cont_t w hwU).mono (fun t ht => lt_of_lt_of_le (lt_min hw₀_gt hw_gt) ht.1)).intervalIntegrable
      have hint0 : IntervalIntegrable (fun t => F w₀ t) volume R_big ‖w₀‖ :=
        ((hF_cont_t w₀ hw₀).mono (fun t ht => lt_of_lt_of_le (lt_min (by linarith) hw₀_gt) ht.1)).intervalIntegrable
      have hsplit : (∫ t in R_big..‖w‖, F w t) - (∫ t in R_big..‖w₀‖, F w₀ t) =
          (∫ t in R_big..‖w₀‖, (F w t - F w₀ t)) + (∫ t in ‖w₀‖..‖w‖, F w t) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
          intervalIntegral.integral_sub hint1 hint0]
        ring
      rw [hsplit]
      have hterm1 : ‖∫ t in R_big..‖w₀‖, (F w t - F w₀ t)‖ ≤ (ε / (2 * Llen)) * |‖w₀‖ - R_big| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        have htI : t ∈ Icc a b := by
          have hlo : a ≤ min R_big ‖w₀‖ := min_le_min le_rfl (by linarith)
          have hhi : max R_big ‖w₀‖ ≤ b := max_le_max le_rfl (by linarith)
          exact ⟨le_trans hlo ht.1.le, le_trans ht.2 hhi⟩
        have hdist_p : dist (w, t) (w₀, t) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          exact lt_of_lt_of_le hw (le_trans (min_le_left _ _) (min_le_right _ _))
        have hlt := huc (w, t) ⟨hw_ball, htI⟩ (w₀, t) ⟨mem_closedBall_self (by linarith), htI⟩ hdist_p
        rw [dist_eq_norm] at hlt
        exact hlt.le
      have hterm2 : ‖∫ t in ‖w₀‖..‖w‖, F w t‖ ≤ C * |‖w‖ - ‖w₀‖| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        have htI : t ∈ Icc a b := by
          have h1 := abs_lt.mp hnorm_diff
          have hlo : a ≤ min ‖w₀‖ ‖w‖ := le_trans (min_le_right _ _) (le_min (by linarith) (by linarith))
          have hhi : max ‖w₀‖ ‖w‖ ≤ b := le_trans (max_le (by linarith) (by linarith)) (le_max_right _ _)
          exact ⟨le_trans hlo ht.1.le, le_trans ht.2 hhi⟩
        exact le_trans (hC0 (w, t) ⟨hw_ball, htI⟩) (le_max_left _ _)
      have h1_lt : (ε / (2 * Llen)) * |‖w₀‖ - R_big| < ε / 2 := by
        have hlt : |‖w₀‖ - R_big| < Llen := by dsimp [Llen]; linarith
        calc (ε / (2 * Llen)) * |‖w₀‖ - R_big| < (ε / (2 * Llen)) * Llen :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε / 2 := by field_simp [hLlen_pos.ne']
      have h2_lt : C * |‖w‖ - ‖w₀‖| < ε / 2 := by
        have hlt : |‖w‖ - ‖w₀‖| < ε / (2 * C) :=
          lt_of_le_of_lt (abs_norm_sub_norm_le w w₀) (lt_of_lt_of_le hw (min_le_right _ _))
        calc C * |‖w‖ - ‖w₀‖| < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hlt hC_pos
          _ = ε / 2 := by field_simp [hC_pos.ne']
      calc ‖(∫ t in R_big..‖w₀‖, (F w t - F w₀ t)) + (∫ t in ‖w₀‖..‖w‖, F w t)‖
          ≤ ‖∫ t in R_big..‖w₀‖, (F w t - F w₀ t)‖ + ‖∫ t in ‖w₀‖..‖w‖, F w t‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hterm1 h1_lt) (lt_of_le_of_lt hterm2 h2_lt)
        _ = ε := add_halves ε
    exact (hlog_cont.add hint_cont).continuousWithinAt
  have hL_diff : DifferentiableOn ℂ L U := by
    intro w₀ hw₀
    have hL_c : ContinuousAt L w₀ := hL_cont.continuousAt (hU_open.mem_nhds hw₀)
    have hnear : ∀ᶠ w in 𝓝 w₀, ‖L w - L w₀‖ < Real.pi := by
      have := Metric.tendsto_nhds.mp hL_c.tendsto Real.pi Real.pi_pos
      filter_upwards [this] with w hw; rwa [dist_eq_norm] at hw
    have hev_eq : L =ᶠ[𝓝 w₀] fun w => L w₀ + Complex.log (deriv Φ w / deriv Φ w₀) := by
      filter_upwards [hnear, hU_open.mem_nhds hw₀] with w hlt hwU
      have him_b := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm _) hlt)
      have hexp : Complex.exp (L w - L w₀) = deriv Φ w / deriv Φ w₀ := by
        rw [Complex.exp_sub, hL_exp w hwU, hL_exp w₀ hw₀]
      have hlog : Complex.log (deriv Φ w / deriv Φ w₀) = L w - L w₀ := by
        rw [← hexp]; exact Complex.log_exp him_b.1 him_b.2.le
      rw [hlog]; ring
    have hquot_diff : DifferentiableAt ℂ (fun w => deriv Φ w / deriv Φ w₀) w₀ :=
      (hΦ'_diff.differentiableAt (hU_open.mem_nhds hw₀)).div_const _
    have h1_slit : deriv Φ w₀ / deriv Φ w₀ ∈ Complex.slitPlane := by
      rw [div_self (hΦ'_ne w₀ hw₀)]
      exact mem_slitPlane_of_norm_sub_one_lt_one (by norm_num)
    have hrhs_diff : DifferentiableAt ℂ (fun w => L w₀ + Complex.log (deriv Φ w / deriv Φ w₀)) w₀ :=
      (differentiableAt_const _).add ((hquot_diff.hasDerivAt.clog h1_slit).differentiableAt)
    exact (hrhs_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
  have hL_eq_log : ∀ w : ℂ, R_big ≤ ‖w‖ → L w = Complex.log (deriv Φ w) := by
    intro w hw
    have hwU : w ∈ U := by show r₀ < ‖w‖; linarith
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u₀ : ℂ := u w
    have hu₀_norm : ‖u₀‖ = 1 := hu_norm w hw0
    let d : ℝ → ℂ := fun t =>
      Complex.log (deriv Φ ((R_big : ℂ) * u₀)) + (∫ s in R_big..t, F w s) -
      Complex.log (deriv Φ ((t : ℂ) * u₀))
    have hd_zero : ∀ t ∈ Icc R_big ‖w‖, HasDerivAt d 0 t := by
      intro t ht
      have ht_gt : r₀ < t := by linarith [ht.1]
      have hmem : (t : ℂ) * u₀ ∈ U := htu_mem w hwU t ht_gt
      have htnorm : ‖(t : ℂ) * u₀‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hu₀_norm, mul_one]
      have hslit : deriv Φ ((t : ℂ) * u₀) ∈ Complex.slitPlane :=
        mem_slitPlane_of_norm_sub_one_lt_one (lt_of_le_of_lt (hΦ_d_half _ (by rw [htnorm]; exact ht.1)) (by norm_num))
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u₀) u₀ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u₀
      have hdΦ' : HasDerivAt (fun s : ℝ => deriv Φ ((s : ℂ) * u₀))
          (deriv (deriv Φ) ((t : ℂ) * u₀) * u₀) t := by
        have hd := (hΦ'_diff.differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
        have hcomp := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        exact hcomp.congr_deriv (by
          change (ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv Φ) ((t : ℂ) * u₀))) u₀ = _
          simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
      have hdlog : HasDerivAt (fun s : ℝ => Complex.log (deriv Φ ((s : ℂ) * u₀))) (F w t) t := by
        have hclog : HasDerivAt Complex.log (deriv Φ ((t : ℂ) * u₀))⁻¹ (deriv Φ ((t : ℂ) * u₀)) := by
          simpa using (hasDerivAt_id (deriv Φ ((t : ℂ) * u₀))).clog hslit
        have hcomp := (hclog.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hdΦ'
        exact hcomp.congr_deriv (by
          change (ContinuousLinearMap.toSpanSingleton ℂ (deriv Φ ((t : ℂ) * u₀))⁻¹)
            (deriv (deriv Φ) ((t : ℂ) * u₀) * u₀) = F w t
          simp [ContinuousLinearMap.toSpanSingleton_apply, F, u₀, div_eq_mul_inv, mul_comm, mul_assoc])
      have hint_int : IntervalIntegrable (fun s : ℝ => F w s) volume R_big t :=
        ((hF_cont_t w hwU).mono (fun s hs => lt_of_lt_of_le (lt_min (by linarith) ht_gt) hs.1)).intervalIntegrable
      have hF_sc : ContinuousAt (fun s : ℝ => F w s) t :=
        (hF_cont_t w hwU).continuousAt (isOpen_Ioi.mem_nhds ht_gt)
      have hF_sm : StronglyMeasurableAtFilter (fun s : ℝ => F w s) (𝓝 t) volume :=
        (hF_cont_t w hwU).stronglyMeasurableAtFilter isOpen_Ioi t ht_gt
      have hdint : HasDerivAt (fun s : ℝ => Complex.log (deriv Φ ((R_big : ℂ) * u₀)) +
          ∫ r in R_big..s, F w r) (F w t) t :=
        (intervalIntegral.integral_hasDerivAt_right hint_int hF_sm hF_sc).const_add _
      exact (hdint.sub hdlog).congr_deriv (sub_self _)
    have hconst : d ‖w‖ = d R_big :=
      eq_of_hasDerivAt_zero_on_convex (convex_Icc R_big ‖w‖) hd_zero
        (right_mem_Icc.mpr hw) (left_mem_Icc.mpr hw)
    have hR0_d : d R_big = 0 := by simp [d]
    have hw_val : ((‖w‖ : ℝ) : ℂ) * u₀ = w := by
      simp only [u₀, u]; exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hwpos.ne')
    rw [hR0_d] at hconst
    simp only [d, hw_val, sub_eq_zero] at hconst
    exact hconst
  let g : ℂ → ℂ := fun w => Complex.exp (L w / 2)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact ((hL_diff.differentiableAt (hU_open.mem_nhds hw)).div_const 2).cexp.differentiableWithinAt
  · intro w hw
    simp only [g, sq, ← Complex.exp_add, add_halves]
    exact hL_exp w hw
  · intro w hw
    simp only [g, hL_eq_log w hw]
  · have hcont_at1 : ContinuousAt (fun z : ℂ => Complex.exp (Complex.log z / 2)) 1 :=
      (Complex.continuous_exp.continuousAt.comp
        ((((hasDerivAt_id (1 : ℂ)).clog (mem_slitPlane_of_norm_sub_one_lt_one (by norm_num))).continuousAt).div_const 2))
    have htend1 : Tendsto (fun w => Complex.exp (Complex.log (deriv Φ w) / 2)) (comap norm atTop) (𝓝 1) := by
      have h := hcont_at1.tendsto.comp hΦ_d_tend
      simpa only [Function.comp_def, Complex.log_one, zero_div, Complex.exp_zero] using h
    refine htend1.congr' ?_
    change ∀ᶠ w in comap norm atTop, _
    rw [Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop R_big] with r hr w hwr
    rw [← hwr] at hr
    simp only [g, hL_eq_log w hr]

/- ### Section 4: Linear contour homotopy, circle integrals, and Bessel's inequality -/

private lemma integral_linear_homotopy_eq {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U)
    {α α' β β' : ℝ → ℂ}
    (hα : ∀ θ : ℝ, HasDerivAt α (α' θ) θ) (hα'_cont : Continuous α')
    (hβ : ∀ θ : ℝ, HasDerivAt β (β' θ) θ) (hβ'_cont : Continuous β')
    (hα_per : α (2 * Real.pi) = α 0) (hβ_per : β (2 * Real.pi) = β 0)
    (hγ_in : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ((1 - s : ℝ) : ℂ) * α θ + (s : ℂ) * β θ ∈ U) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), H (α θ) * α' θ) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi), H (β θ) * β' θ) := by
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun θ => (hα θ).continuousAt
  have hβ_cont : Continuous β := continuous_iff_continuousAt.mpr fun θ => (hβ θ).continuousAt
  have hH'_diff : DifferentiableOn ℂ (deriv H) U := hH.deriv hU
  let γ : ℝ → ℝ → ℂ := fun s θ => ((1 - s : ℝ) : ℂ) * α θ + (s : ℂ) * β θ
  let γ_θ : ℝ → ℝ → ℂ := fun s θ => ((1 - s : ℝ) : ℂ) * α' θ + (s : ℂ) * β' θ
  let γ_s : ℝ → ℂ := fun θ => β θ - α θ
  let F : ℝ → ℂ := fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi), H (γ s θ) * γ_θ s θ
  have hF_deriv0 : ∀ s₀ ∈ Icc (0 : ℝ) 1, HasDerivAt F 0 s₀ := by
    intro s₀ hs₀
    have hK0_comp : IsCompact ((fun θ => γ s₀ θ) '' Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.image (by fun_prop)
    have hK0_sub : ((fun θ => γ s₀ θ) '' Icc (0 : ℝ) (2 * Real.pi)) ⊆ U := by
      rintro _ ⟨θ, hθ, rfl⟩; exact hγ_in s₀ hs₀ θ hθ
    obtain ⟨d, hd_pos, hd_sub⟩ := hK0_comp.exists_thickening_subset_open hU hK0_sub
    obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (by fun_prop : Continuous γ_s).continuousOn
    let B : ℝ := max B0 0 + 1
    have hB_pos : 0 < B := by dsimp [B]; linarith [le_max_right B0 0]
    let δ : ℝ := d / (2 * B)
    have hδ : 0 < δ := div_pos hd_pos (by linarith)
    have hγ_ball : ∀ s ∈ closedBall s₀ δ, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), γ s θ ∈ U := fun s hs θ hθ => by
      apply hd_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨γ s₀ θ, ⟨θ, hθ, rfl⟩, ?_⟩
      have hdiff : γ s θ - γ s₀ θ = ((s - s₀ : ℝ) : ℂ) * γ_s θ := by
        simp only [γ, γ_s]; push_cast; ring
      rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real]
      have hs_le : ‖s - s₀‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hs
      have hγs_le : ‖γ_s θ‖ ≤ B := by
        have := le_trans (hB0 θ hθ) (le_max_left B0 0)
        dsimp [B]; linarith
      calc ‖s - s₀‖ * ‖γ_s θ‖ ≤ δ * B := mul_le_mul hs_le hγs_le (norm_nonneg _) hδ.le
        _ = d / 2 := by dsimp [δ]; field_simp [hB_pos.ne']
        _ < d := by linarith
    let P : Set (ℝ × ℝ) := closedBall s₀ δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hP_comp : IsCompact P := (isCompact_closedBall s₀ δ).prod isCompact_Icc
    let G : ℝ → ℝ → ℂ := fun s θ => H (γ s θ) * γ_θ s θ
    let G' : ℝ → ℝ → ℂ := fun s θ =>
      deriv H (γ s θ) * γ_s θ * γ_θ s θ + H (γ s θ) * (β' θ - α' θ)
    have hG'_cont : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) P := by
      have hγ_c : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) := by fun_prop
      have hγθ_c : Continuous (fun p : ℝ × ℝ => γ_θ p.1 p.2) := by fun_prop
      have hγs_c : Continuous (fun p : ℝ × ℝ => γ_s p.2) := by fun_prop
      have hdiff_c : Continuous (fun p : ℝ × ℝ => β' p.2 - α' p.2) := by fun_prop
      have hH_c : ContinuousOn (fun p : ℝ × ℝ => H (γ p.1 p.2)) P :=
        hH.continuousOn.comp hγ_c.continuousOn (fun p hp => hγ_ball p.1 hp.1 p.2 hp.2)
      have hH'_c : ContinuousOn (fun p : ℝ × ℝ => deriv H (γ p.1 p.2)) P :=
        hH'_diff.continuousOn.comp hγ_c.continuousOn (fun p hp => hγ_ball p.1 hp.1 p.2 hp.2)
      exact ((hH'_c.mul hγs_c.continuousOn).mul hγθ_c.continuousOn).add
        (hH_c.mul hdiff_c.continuousOn)
    obtain ⟨M0, hM0⟩ := hP_comp.exists_bound_of_continuousOn hG'_cont
    let M : ℝ := max M0 0
    have hG_deriv : ∀ s ∈ ball s₀ δ, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun r : ℝ => G r θ) (G' s θ) s := by
      intro s hs θ hθ
      have hγ_in_U : γ s θ ∈ U := hγ_ball s (ball_subset_closedBall hs) θ hθ
      have h_lin : ∀ c₁ c₂ : ℂ, HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ) * c₁ + (r : ℂ) * c₂) (c₂ - c₁) s := by
        intro c₁ c₂
        have h1 : HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ) * c₁) ((-1 : ℂ) * c₁) s := by
          have := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp).mul_const c₁
          exact this.congr_deriv (by simp)
        have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * c₂) ((1 : ℂ) * c₂) s :=
          ((hasDerivAt_id s).ofReal_comp).mul_const c₂
        exact (h1.add h2).congr_deriv (by ring)
      have hγ_d : HasDerivAt (fun r : ℝ => γ r θ) (γ_s θ) s := h_lin (α θ) (β θ)
      have hγθ_d : HasDerivAt (fun r : ℝ => γ_θ r θ) (β' θ - α' θ) s := h_lin (α' θ) (β' θ)
      have hH_d : HasDerivAt (fun r : ℝ => H (γ r θ)) (deriv H (γ s θ) * γ_s θ) s := by
        have hd := (hH.differentiableAt (hU.mem_nhds hγ_in_U)).hasDerivAt
        have hcomp := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγ_d
        exact hcomp.congr_deriv (by
          change (ContinuousLinearMap.toSpanSingleton ℂ (deriv H (γ s θ))) (γ_s θ) = _
          simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
      exact (hH_d.mul hγθ_d).congr_deriv (by simp [G'])
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have : IsFiniteMeasure μ := ⟨by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
    have hF_eq : ∀ s : ℝ, F s = ∫ θ, G s θ ∂μ := fun s => by
      simp only [F, G, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), μ]
    have hG_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (fun θ => G s θ) μ := by
      filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
      have hcont : ContinuousOn (fun θ => G s θ) (Icc (0 : ℝ) (2 * Real.pi)) :=
        (hH.continuousOn.comp (by fun_prop : Continuous fun θ => γ s θ).continuousOn
          (fun θ hθ => hγ_ball s (ball_subset_closedBall hs) θ hθ)).mul
          (by fun_prop : Continuous fun θ => γ_θ s θ).continuousOn
      exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hG_int : Integrable (fun θ => G s₀ θ) μ := by
      have hcont : ContinuousOn (fun θ => G s₀ θ) (Icc (0 : ℝ) (2 * Real.pi)) :=
        (hH.continuousOn.comp (by fun_prop : Continuous fun θ => γ s₀ θ).continuousOn
          (fun θ hθ => hγ_ball s₀ (mem_closedBall_self hδ.le) θ hθ)).mul
          (by fun_prop : Continuous fun θ => γ_θ s₀ θ).continuousOn
      exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hG'_cont_s0 : ContinuousOn (fun θ => G' s₀ θ) (Icc (0 : ℝ) (2 * Real.pi)) := by
      have hH_c : ContinuousOn (fun θ => H (γ s₀ θ)) (Icc (0 : ℝ) (2 * Real.pi)) :=
        hH.continuousOn.comp (by fun_prop : Continuous fun θ => γ s₀ θ).continuousOn
          (fun θ hθ => hγ_ball s₀ (mem_closedBall_self hδ.le) θ hθ)
      have hH'_c : ContinuousOn (fun θ => deriv H (γ s₀ θ)) (Icc (0 : ℝ) (2 * Real.pi)) :=
        hH'_diff.continuousOn.comp (by fun_prop : Continuous fun θ => γ s₀ θ).continuousOn
          (fun θ hθ => hγ_ball s₀ (mem_closedBall_self hδ.le) θ hθ)
      exact ((hH'_c.mul (by fun_prop : Continuous γ_s).continuousOn).mul
        (by fun_prop : Continuous fun θ => γ_θ s₀ θ).continuousOn).add
        (hH_c.mul (by fun_prop : Continuous fun θ => β' θ - α' θ).continuousOn)
    have hG'_meas : AEStronglyMeasurable (fun θ => G' s₀ θ) μ :=
      (hG'_cont_s0.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hbound : ∀ᵐ θ ∂μ, ∀ s ∈ ball s₀ δ, ‖G' s θ‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ s hs
      exact le_trans (hM0 (s, θ) ⟨ball_subset_closedBall hs, Ioc_subset_Icc_self hθ⟩) (le_max_left _ _)
    have hderiv_ae : ∀ᵐ θ ∂μ, ∀ s ∈ ball s₀ δ, HasDerivAt (fun r => G r θ) (G' s θ) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ s hs
      exact hG_deriv s hs θ (Ioc_subset_Icc_self hθ)
    have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
      hG_meas hG_int hG'_meas hbound (integrable_const M) hderiv_ae).2
    have hleibF : HasDerivAt F (∫ θ in (0 : ℝ)..(2 * Real.pi), G' s₀ θ) s₀ := by
      have h1 : (∫ θ, G' s₀ θ ∂μ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), G' s₀ θ :=
        (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).symm
      rw [← h1]
      exact hleib.congr_of_eventuallyEq (Eventually.of_forall hF_eq)
    have hFTC : (∫ θ in (0 : ℝ)..(2 * Real.pi), G' s₀ θ) = 0 := by
      let P_θ : ℝ → ℂ := fun θ => H (γ s₀ θ) * γ_s θ
      have hP_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt P_θ (G' s₀ θ) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        have hγ_in_U : γ s₀ θ ∈ U := hγ_ball s₀ (mem_closedBall_self hδ.le) θ hθ
        have hγ_dθ : HasDerivAt (fun t : ℝ => γ s₀ t) (γ_θ s₀ θ) θ :=
          ((hα θ).const_mul _).add ((hβ θ).const_mul _)
        have hH_dθ : HasDerivAt (fun t : ℝ => H (γ s₀ t)) (deriv H (γ s₀ θ) * γ_θ s₀ θ) θ := by
          have hd := (hH.differentiableAt (hU.mem_nhds hγ_in_U)).hasDerivAt
          have hcomp := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hγ_dθ
          exact hcomp.congr_deriv (by
            change (ContinuousLinearMap.toSpanSingleton ℂ (deriv H (γ s₀ θ))) (γ_θ s₀ θ) = _
            simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
        have hγs_dθ : HasDerivAt γ_s (β' θ - α' θ) θ := (hβ θ).sub (hα θ)
        exact (hH_dθ.mul hγs_dθ).congr_deriv (by simp [G']; ring)
      have hG'_int : IntervalIntegrable (fun θ => G' s₀ θ) volume 0 (2 * Real.pi) :=
        hG'_cont_s0.intervalIntegrable_of_Icc (by positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hG'_int]
      simp [P_θ, γ, γ_s, hα_per, hβ_per]
    rwa [hFTC] at hleibF
  have hconst : F 0 = F 1 :=
    eq_of_hasDerivAt_zero_on_convex (convex_Icc (0 : ℝ) 1) hF_deriv0
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [F, γ, γ_θ] using hconst

private lemma circleIntegral_eq_of_differentiableOn {a r₁ r₂ : ℝ} (hr₁ : a < r₁) (hr₂ : a < r₂)
    (ha : 0 ≤ a) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H {w : ℂ | a < ‖w‖}) :
    circleIntegral H 0 r₁ = circleIntegral H 0 r₂ := by
  have hopen : IsOpen {w : ℂ | a < ‖w‖} := isOpen_lt continuous_const continuous_norm
  let α : ℝ → ℂ := fun θ => (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let α' : ℝ → ℂ := fun θ => (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I
  let β : ℝ → ℂ := fun θ => (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let β' : ℝ → ℂ := fun θ => (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I
  have hα : ∀ θ : ℝ, HasDerivAt α (α' θ) θ := fun θ => by
    have hd := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)
    exact (hd.const_mul (r₁ : ℂ)).congr_deriv (by simp [α']; ring)
  have hβ : ∀ θ : ℝ, HasDerivAt β (β' θ) θ := fun θ => by
    have hd := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)
    exact (hd.const_mul (r₂ : ℂ)).congr_deriv (by simp [β']; ring)
  have hhom := integral_linear_homotopy_eq hopen hH hα (by fun_prop) hβ (by fun_prop)
    (by simp [α, Complex.exp_two_pi_mul_I]) (by simp [β, Complex.exp_two_pi_mul_I])
    (fun s hs θ _ => by
      show a < ‖((1 - s : ℝ) : ℂ) * α θ + (s : ℂ) * β θ‖
      have hfac : ((1 - s : ℝ) : ℂ) * α θ + (s : ℂ) * β θ =
          (((1 - s) * r₁ + s * r₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp only [α, β]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpos : a < (1 - s) * r₁ + s * r₂ := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · linarith
        · nlinarith [hs.2, hr₁, hr₂]
      rw [Real.norm_of_nonneg (by linarith [ha, hpos])]
      exact hpos)
  unfold circleIntegral
  have h1 : ∀ θ : ℝ, deriv (circleMap 0 r₁) θ • H (circleMap 0 r₁ θ) = H (α θ) * α' θ := by
    intro θ; simp [circleMap, α, α', deriv_circleMap, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have h2 : ∀ θ : ℝ, deriv (circleMap 0 r₂) θ • H (circleMap 0 r₂ θ) = H (β θ) * β' θ := by
    intro θ; simp [circleMap, β, β', deriv_circleMap, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  simp_rw [h1, h2]
  exact hhom

private lemma integral_exp_nat_mul_I_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
  have hn0 : (n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
  let F : ℝ → ℂ := fun θ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) / ((n : ℂ) * Complex.I)
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t : ℝ => (n : ℂ) * (t : ℂ) * Complex.I) ((n : ℂ) * Complex.I) θ :=
      (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const Complex.I).congr_deriv (by simp)
    have hexp := (Complex.hasDerivAt_exp _).comp θ hlin
    exact (hexp.div_const ((n : ℂ) * Complex.I)).congr_deriv (mul_div_cancel_right₀ _ hn0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun θ : ℝ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable 0 (2 * Real.pi))]
  simp only [F, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  have hexp2pi : Complex.exp ((n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have : (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hexp2pi, sub_self]

private lemma bessel_two_terms {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℂ} (hh : Continuous h) :
    2 * Real.pi *
      (‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ‖ ^ 2 +
       ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2) ≤
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2 := by
  let c0 : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ
  let cn : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)
  let e : ℝ → ℂ := fun θ => Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))
  let ebar : ℝ → ℂ := fun θ => Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)
  have he_star : ∀ θ : ℝ, starRingEnd ℂ (e θ) = ebar θ := by
    intro θ
    simp only [e, ebar, ← Complex.exp_conj]
    congr 1
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have he_norm : ∀ θ : ℝ, ‖e θ‖ = 1 := by
    intro θ
    have : -((n : ℂ) * (θ : ℂ) * Complex.I) = ((-(n * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [e, this, Complex.norm_exp_ofReal_mul_I]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi_pos.ne'
  have hc0_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ) = (2 * Real.pi : ℂ) * c0 := by
    simp only [c0, mul_inv_cancel_left₀ hpi_ne]
  have hcn_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * ebar θ) = (2 * Real.pi : ℂ) * cn := by
    simp only [cn, ebar, mul_inv_cancel_left₀ hpi_ne]
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ - (c0 + cn * e θ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _
  have hexpand : ∀ θ : ℝ, ‖h θ - (c0 + cn * e θ)‖ ^ 2 =
      ‖h θ‖ ^ 2 - 2 * ((h θ * starRingEnd ℂ c0).re) -
      2 * ((h θ * ebar θ * starRingEnd ℂ cn).re) +
      ‖c0‖ ^ 2 + ‖cn‖ ^ 2 + 2 * ((c0 * starRingEnd ℂ cn * ebar θ).re) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have h1 := Complex.normSq_sub (h θ) (c0 + cn * e θ)
    have h2 := Complex.normSq_add c0 (cn * e θ)
    have h3 : Complex.normSq (cn * e θ) = Complex.normSq cn := by
      rw [map_mul, Complex.normSq_eq_norm_sq (e θ), he_norm θ, one_pow, mul_one]
    rw [h1, h2, h3]
    simp only [map_add, map_mul, he_star θ, mul_add, Complex.add_re]
    have h4 : h θ * (starRingEnd ℂ cn * ebar θ) = h θ * ebar θ * starRingEnd ℂ cn := by ring
    have h5 : c0 * (starRingEnd ℂ cn * ebar θ) = c0 * starRingEnd ℂ cn * ebar θ := by ring
    rw [h4, h5]; ring
  simp_rw [hexpand] at hnonneg
  have hi_h2 : IntervalIntegrable (fun θ => ‖h θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hh.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hi_c0 : IntervalIntegrable (fun θ => 2 * (h θ * starRingEnd ℂ c0).re) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ => 2 * (h θ * starRingEnd ℂ c0).re).intervalIntegrable 0 (2 * Real.pi)
  have hi_cn : IntervalIntegrable (fun θ => 2 * (h θ * ebar θ * starRingEnd ℂ cn).re) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ => 2 * (h θ * ebar θ * starRingEnd ℂ cn).re).intervalIntegrable 0 (2 * Real.pi)
  have hi_cross : IntervalIntegrable (fun θ => 2 * (c0 * starRingEnd ℂ cn * ebar θ).re) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ => 2 * (c0 * starRingEnd ℂ cn * ebar θ).re).intervalIntegrable 0 (2 * Real.pi)
  have hi_const1 : IntervalIntegrable (fun _ : ℝ => ‖c0‖ ^ 2) volume 0 (2 * Real.pi) := intervalIntegrable_const
  have hi_const2 : IntervalIntegrable (fun _ : ℝ => ‖cn‖ ^ 2) volume 0 (2 * Real.pi) := intervalIntegrable_const
  have hre_mul_normSq : ∀ z : ℂ, ((2 * Real.pi : ℂ) * (Complex.normSq z : ℂ)).re = 2 * Real.pi * ‖z‖ ^ 2 := by
    intro z
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hI1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * (h θ * starRingEnd ℂ c0).re) =
      2 * (2 * Real.pi * ‖c0‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul]
    have hre : (∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ * starRingEnd ℂ c0).re) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * starRingEnd ℂ c0)).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm
        ((by fun_prop : Continuous fun θ => h θ * starRingEnd ℂ c0).intervalIntegrable (μ := volume) 0 (2 * Real.pi)))
    rw [hre, intervalIntegral.integral_mul_const, hc0_int, mul_assoc, Complex.mul_conj, hre_mul_normSq]
  have hI2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * (h θ * ebar θ * starRingEnd ℂ cn).re) =
      2 * (2 * Real.pi * ‖cn‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul]
    have hre : (∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ * ebar θ * starRingEnd ℂ cn).re) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * ebar θ * starRingEnd ℂ cn)).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm
        ((by fun_prop : Continuous fun θ => h θ * ebar θ * starRingEnd ℂ cn).intervalIntegrable (μ := volume) 0 (2 * Real.pi)))
    rw [hre, intervalIntegral.integral_mul_const, hcn_int, mul_assoc, Complex.mul_conj, hre_mul_normSq]
  have hI3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * (c0 * starRingEnd ℂ cn * ebar θ).re) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hre : (∫ θ in (0 : ℝ)..(2 * Real.pi), (c0 * starRingEnd ℂ cn * ebar θ).re) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), c0 * starRingEnd ℂ cn * ebar θ)).re := by
      simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm
        ((by fun_prop : Continuous fun θ => c0 * starRingEnd ℂ cn * ebar θ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)))
    rw [hre, intervalIntegral.integral_const_mul, integral_exp_nat_mul_I_eq_zero hn, mul_zero,
      Complex.zero_re, mul_zero]
  rw [intervalIntegral.integral_add (hi_h2.sub hi_c0 |>.sub hi_cn |>.add hi_const1 |>.add hi_const2) hi_cross,
    intervalIntegral.integral_add (hi_h2.sub hi_c0 |>.sub hi_cn |>.add hi_const1) hi_const2,
    intervalIntegral.integral_add (hi_h2.sub hi_c0 |>.sub hi_cn) hi_const1,
    intervalIntegral.integral_sub (hi_h2.sub hi_c0) hi_cn,
    intervalIntegral.integral_sub hi_h2 hi_c0,
    hI1, hI2, hI3, intervalIntegral.integral_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, smul_eq_mul] at hnonneg
  linarith

/- ### Section 5: 1D Hausdorff measure lower bound and main theorem H1 -/

private lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [hleft y hy]
        · intro hx; exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]

private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j := by
    have : gridPt a b M 0 = a := by simp [gridPt]
    exact this.symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b := by
    have hend : gridPt a b M M = b := by
      unfold gridPt
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    exact (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq hend
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma ofReal_integral_le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hmeas_sum : ∀ M : ℕ, 0 < M →
        ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ≤
        (μH[1] : Measure ℂ) (γ '' Icc a b) := by
      intro M hM
      have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
          (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
        intro i hi j hj hij
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        have hxI : x ∈ Icc a b := gridPt_Icc_subset hab hM (Finset.mem_range.mp hi) (Ioo_subset_Icc_self hx)
        have hyI : y ∈ Icc a b := gridPt_Icc_subset hab hM (Finset.mem_range.mp hj) (Ioo_subset_Icc_self hy)
        have hxy : x = y := hinj hxI hyI hyx.symm
        subst hxy
        rcases lt_or_gt_of_ne hij with hlt' | hgt'
        · have := gridPt_mono hab M (by omega : i + 1 ≤ j); linarith [hx.2, hy.1]
        · have := gridPt_mono hab M (by omega : j + 1 ≤ i); linarith [hy.2, hx.1]
      have hmeas_piece : ∀ j ∈ Finset.range M,
          MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
        intro j hj
        have hsub := gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)
        have hIoo_eq : Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
            ⋃ k : ℕ, Icc (gridPt a b M j + (k + 1 : ℝ)⁻¹) (gridPt a b M (j + 1) - (k + 1 : ℝ)⁻¹) := by
          ext x
          simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Icc]
          constructor
          · intro hx
            obtain ⟨k, hk⟩ := exists_nat_gt (max (x - gridPt a b M j)⁻¹ (gridPt a b M (j + 1) - x)⁻¹)
            refine ⟨k, ?_, ?_⟩
            · have h1 : (x - gridPt a b M j)⁻¹ < (k : ℝ) + 1 :=
                lt_of_le_of_lt (le_max_left _ _) (lt_trans hk (by linarith))
              have h2 := (inv_lt_comm₀ (by linarith [hx.1]) (by positivity)).mp h1
              linarith
            · have h1 : (gridPt a b M (j + 1) - x)⁻¹ < (k : ℝ) + 1 :=
                lt_of_le_of_lt (le_max_right _ _) (lt_trans hk (by linarith))
              have h2 := (inv_lt_comm₀ (by linarith [hx.2]) (by positivity)).mp h1
              linarith
          · rintro ⟨k, h1, h2⟩
            have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
            exact ⟨by linarith, by linarith⟩
        rw [hIoo_eq, Set.image_iUnion]
        refine MeasurableSet.iUnion fun k => ?_
        have hsubk : Icc (gridPt a b M j + (k + 1 : ℝ)⁻¹) (gridPt a b M (j + 1) - (k + 1 : ℝ)⁻¹) ⊆ Icc a b :=
          fun x hx => hsub ⟨by linarith [hx.1, (show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity)],
            by linarith [hx.2, (show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity)]⟩
        exact (isCompact_Icc.image_of_continuousOn (hγ_cont.mono hsubk)).isClosed.measurableSet
      rw [← measure_biUnion_finset hdisj hmeas_piece]
      refine measure_mono ?_
      rw [Set.iUnion₂_subset_iff]
      intro j hj
      exact image_mono ((Set.Ioo_subset_Icc_self).trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
    have hε_bound : ∀ ε > 0,
        ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
      intro ε hε
      have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hγ'_cont
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
      obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
      have hM_pos : 0 < M := by
        by_contra h0
        have : M = 0 := by omega
        subst this; simp at hM_gt
        linarith [div_pos (sub_pos.mpr hlt) hδ]
      have hstep_lt : (b - a) / (M : ℝ) < δ := by
        have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        rw [div_lt_iff₀ hM_posR]
        have := (div_lt_iff₀ hδ).mp hM_gt
        linarith
      have hpiece_le : ∀ j ∈ Finset.range M,
          ENNReal.ofReal ((∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖γ' t‖) -
            2 * ε * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        let t₀ := gridPt a b M j
        let t₁ := gridPt a b M (j + 1)
        have hsub := gridPt_Icc_subset hab hM_pos hj'
        have ht_diff : t₁ - t₀ = (b - a) / (M : ℝ) := by
          simp only [t₀, t₁, gridPt]; push_cast; ring
        have ht_le : t₀ ≤ t₁ := by
          have : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
          linarith
        have hclose : ∀ t ∈ Icc t₀ t₁, ‖γ' t - γ' t₀‖ ≤ ε := by
          intro t ht
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2]
          have hlt := huc t (hsub ht) t₀ (hsub (left_mem_Icc.mpr ht_le)) hdist
          rw [dist_eq_norm] at hlt
          exact hlt.le
        have hnorm_ge : ∀ x ∈ Ioo t₀ t₁, ∀ y ∈ Ioo t₀ t₁,
            (max 0 (‖γ' t₀‖ - ε)) * ‖x - y‖ ≤ ‖γ x - γ y‖ := by
          intro x hx y hy
          by_cases hpos : 0 ≤ ‖γ' t₀‖ - ε
          · rw [max_eq_right hpos]
            have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
              (f := fun t : ℝ => γ t - (t : ℂ) * γ' t₀) (C := ε)
              (fun t ht => ((hderiv t (hsub ht)).sub
                (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (γ' t₀))).differentiableAt)
              (fun t ht => by
                have hd : HasDerivAt (fun s : ℝ => γ s - (s : ℂ) * γ' t₀) (γ' t - γ' t₀) t :=
                  (hderiv t (hsub ht)).sub
                    (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (γ' t₀))
                rw [hd.deriv]
                exact hclose t ht)
              (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx)
            have htri : ‖((x : ℂ) - (y : ℂ)) * γ' t₀‖ - ‖γ x - γ y‖ ≤
                ‖(γ x - (x : ℂ) * γ' t₀) - (γ y - (y : ℂ) * γ' t₀)‖ := by
              have h1 := norm_sub_norm_le (((x : ℂ) - (y : ℂ)) * γ' t₀) (γ x - γ y)
              have heq : ((x : ℂ) - (y : ℂ)) * γ' t₀ - (γ x - γ y) =
                  -((γ x - (x : ℂ) * γ' t₀) - (γ y - (y : ℂ) * γ' t₀)) := by ring
              rw [heq, norm_neg] at h1
              exact h1
            have hnorm_mul : ‖((x : ℂ) - (y : ℂ)) * γ' t₀‖ = ‖γ' t₀‖ * ‖x - y‖ := by
              rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, mul_comm]
            rw [hnorm_mul] at htri
            linarith
          · rw [max_eq_left (le_of_not_ge hpos), zero_mul]
            exact norm_nonneg _
        have hhaus := le_hausdorffMeasure_one_image_of_norm_ge (le_max_left 0 (‖γ' t₀‖ - ε)) hnorm_ge
        rw [Real.volume_Ioo, ht_diff] at hhaus
        have hint_le : (∫ t in t₀..t₁, ‖γ' t‖) ≤ (‖γ' t₀‖ + ε) * ((b - a) / (M : ℝ)) := by
          have h1 : (∫ t in t₀..t₁, ‖γ' t‖) ≤ ∫ _t in t₀..t₁, (‖γ' t₀‖ + ε) := by
            refine intervalIntegral.integral_mono_on ht_le
              ((hγ'_cont.mono hsub).norm.intervalIntegrable_of_Icc ht_le)
              intervalIntegrable_const fun t ht => ?_
            have := norm_add_le (γ' t - γ' t₀) (γ' t₀)
            simp only [sub_add_cancel] at this
            linarith [hclose t ht]
          have h2 : (∫ _t in t₀..t₁, (‖γ' t₀‖ + ε)) = (‖γ' t₀‖ + ε) * ((b - a) / (M : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, ht_diff]; ring
          linarith
        have hreal_le : (∫ t in t₀..t₁, ‖γ' t‖) - 2 * ε * ((b - a) / (M : ℝ)) ≤
            max 0 (‖γ' t₀‖ - ε) * ((b - a) / (M : ℝ)) := by
          have hstep_nn : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
          calc (∫ t in t₀..t₁, ‖γ' t‖) - 2 * ε * ((b - a) / (M : ℝ))
              ≤ (‖γ' t₀‖ + ε) * ((b - a) / (M : ℝ)) - 2 * ε * ((b - a) / (M : ℝ)) := by linarith
            _ = (‖γ' t₀‖ - ε) * ((b - a) / (M : ℝ)) := by ring
            _ ≤ max 0 (‖γ' t₀‖ - ε) * ((b - a) / (M : ℝ)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) hstep_nn
        calc ENNReal.ofReal ((∫ t in t₀..t₁, ‖γ' t‖) - 2 * ε * ((b - a) / (M : ℝ)))
            ≤ ENNReal.ofReal (max 0 (‖γ' t₀‖ - ε) * ((b - a) / (M : ℝ))) :=
              ENNReal.ofReal_le_ofReal hreal_le
          _ = ENNReal.ofReal (max 0 (‖γ' t₀‖ - ε)) * ENNReal.ofReal ((b - a) / (M : ℝ)) :=
              ENNReal.ofReal_mul (le_max_left _ _)
          _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo t₀ t₁) := hhaus
      have hsum_int : ∑ j ∈ Finset.range M, ∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖γ' t‖ =
          ∫ t in a..b, ‖γ' t‖ := by
        have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := gridPt a b M)
          (f := fun t => ‖γ' t‖) (n := M) fun k hk => by
            have hsub := gridPt_Icc_subset hab hM_pos hk
            have ht_le : gridPt a b M k ≤ gridPt a b M (k + 1) := gridPt_mono hab M (by omega)
            exact (hγ'_cont.mono hsub).norm.intervalIntegrable_of_Icc ht_le
        have h0 : gridPt a b M 0 = a := by simp [gridPt]
        have hM_end : gridPt a b M M = b := by
          unfold gridPt; have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hM0]; ring
        rwa [h0, hM_end] at h1
      have hsum_eps : ∑ _j ∈ Finset.range M, 2 * ε * ((b - a) / (M : ℝ)) = 2 * ε * (b - a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hM0]
      have hsub_sum : (∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a) =
          ∑ j ∈ Finset.range M, ((∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖γ' t‖) -
            2 * ε * ((b - a) / (M : ℝ))) := by
        rw [Finset.sum_sub_distrib, hsum_int, hsum_eps]
      have hofReal_sum_le : ∀ (s : Finset ℕ) (f : ℕ → ℝ),
          ENNReal.ofReal (∑ j ∈ s, f j) ≤ ∑ j ∈ s, ENNReal.ofReal (f j) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans ENNReal.ofReal_add_le (add_le_add le_rfl ih)
      calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
          = ENNReal.ofReal (∑ j ∈ Finset.range M,
              ((∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖γ' t‖) -
                2 * ε * ((b - a) / (M : ℝ)))) := by rw [hsub_sum]
        _ ≤ ∑ j ∈ Finset.range M, ENNReal.ofReal
              ((∫ t in gridPt a b M j..gridPt a b M (j + 1), ‖γ' t‖) -
                2 * ε * ((b - a) / (M : ℝ))) := hofReal_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range M,
              (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) :=
            Finset.sum_le_sum hpiece_le
        _ ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := hmeas_sum M hM_pos
    have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (ENNReal.ofReal (∫ t in a..b, ‖γ' t‖))) := by
      have hlin : Tendsto (fun ε : ℝ => (∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
          (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ t in a..b, ‖γ' t‖)) := by
        have hc : Continuous (fun ε : ℝ => (∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) := by fun_prop
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [mul_zero, zero_mul, sub_zero] using ht
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlin
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hε_bound ε hε)

private lemma circleIntegral_g_div_w {r₀ r : ℝ} (hr₀ : 1 < r₀) (hr₀_lt_r : r₀ < r)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g {w : ℂ | r₀ < ‖w‖})
    (hg_tend : Tendsto g (comap norm atTop) (𝓝 1)) :
    circleIntegral (fun w => w⁻¹ * g w) 0 r = 2 * Real.pi * Complex.I := by
  let U : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hdiff_inv : DifferentiableOn ℂ (fun w => w⁻¹ * g w) U := by
    intro w hw
    have hw_gt : r₀ < ‖w‖ := hw
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_gt; linarith
    exact ((differentiableAt_id.inv hw0).mul (hg_diff.differentiableAt (hU_open.mem_nhds hw))).differentiableWithinAt
  have hconst_R : ∀ R : ℝ, r₀ < R →
      circleIntegral (fun w => w⁻¹ * g w) 0 r = circleIntegral (fun w => w⁻¹ * g w) 0 R :=
    fun R hR => circleIntegral_eq_of_differentiableOn hr₀_lt_r hR (by linarith) hdiff_inv
  have htend : Tendsto (fun R : ℝ => circleIntegral (fun w => w⁻¹ * g w) 0 R) atTop
      (𝓝 (2 * Real.pi * Complex.I)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hg_ev := Metric.tendsto_nhds.mp hg_tend (ε / (4 * Real.pi)) (by positivity)
    rw [Filter.eventually_comap] at hg_ev
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hg_ev
    filter_upwards [Filter.eventually_ge_atTop (max M (r₀ + 1))] with R hR
    have hR_gt : r₀ < R := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hR)
    have hR_pos : 0 < R := by linarith
    have hR_M : M ≤ R := le_trans (le_max_left _ _) hR
    have hrewrite : circleIntegral (fun w => w⁻¹ * g w) 0 R - 2 * Real.pi * Complex.I =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1) := by
      unfold circleIntegral
      have hpt : ∀ θ : ℝ, deriv (circleMap 0 R) θ •
          ((circleMap 0 R θ)⁻¹ * g (circleMap 0 R θ)) =
          Complex.I * g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        intro θ
        have hcm_ne : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') (Complex.exp_ne_zero _)
        simp only [circleMap, zero_add, deriv_circleMap, smul_eq_mul]
        calc ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
                g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = (((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              (Complex.I * g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by ring
          _ = Complex.I * g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              rw [mul_inv_cancel₀ hcm_ne, one_mul]
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul]
      have hcont : Continuous (fun θ : ℝ => g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hg_diff.continuousOn.comp_continuous (by fun_prop) (fun θ => by
          show r₀ < ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hR_gt)
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      push_cast; ring
    rw [dist_eq_norm, hrewrite, norm_mul, Complex.norm_I, one_mul]
    have hle_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - 1)‖ ≤
        (ε / (4 * Real.pi)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      have hnorm_pt : ‖(R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlt := hM R hR_M ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) hnorm_pt
      rw [dist_eq_norm] at hlt
      exact hlt.le
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hle_int
    have hhalf : (ε / (4 * Real.pi)) * (2 * Real.pi) = ε / 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]; ring
    linarith
  have hconst_ev : (fun R : ℝ => circleIntegral (fun w => w⁻¹ * g w) 0 R) =ᶠ[atTop]
      fun _ => circleIntegral (fun w => w⁻¹ * g w) 0 r := by
    filter_upwards [Filter.eventually_gt_atTop r₀] with R hR
    exact (hconst_R R hR).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) htend

private lemma circleIntegral_w_pow_g_eq {n : ℕ} (hn2 : 2 ≤ n) {Q : ℂ[X]} (hQ : Q.Monic)
    (hdQ : Q.natDegree = n) {r₀ r R_big : ℝ} (hr₀ : 1 < r₀) (hr₀_lt_r : r₀ < r)
    (hRbig_r0 : r₀ + 1 ≤ R_big)
    {Φ g : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | r₀ < ‖w‖})
    (hΦ_left : ∀ z : ℂ, R_big ≤ ‖z‖ → Φ (psi n Q z) = z)
    (hg_diff : DifferentiableOn ℂ g {w : ℂ | r₀ < ‖w‖})
    (hg_log : ∀ w : ℂ, R_big ≤ ‖w‖ → g w = Complex.exp (Complex.log (deriv Φ w) / 2)) :
    circleIntegral (fun w => w ^ (n - 1) * g w) 0 r =
    circleIntegral (fun z => z ^ (n - 1) *
      (qNorm n Q z) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (qDerivNorm n Q z) ^ (1 / 2 : ℂ)) 0 (R0 n Q) := by
  have hR0 : 2 ≤ R0 n Q := two_le_R0 hQ hdQ
  let U : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  let FQ : ℂ → ℂ := fun z => z ^ (n - 1) *
    (qNorm n Q z) ^ ((1 - 1 / (n : ℂ)) / 2) *
    (qDerivNorm n Q z) ^ (1 / 2 : ℂ)
  let B_psi : ℝ := 4 * (R0 n Q - 2)
  let R_huge : ℝ := max (max (R_big + B_psi + 1) (4 * (R0 n Q - 2) + 4)) (2 * R0 n Q + 1)
  have hRh_Rbig : R_big + B_psi + 1 ≤ R_huge := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRh_4 : 4 * (R0 n Q - 2) + 4 ≤ R_huge := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRh_2R0 : 2 * R0 n Q + 1 ≤ R_huge := le_max_right _ _
  have hRh_r0 : r₀ < R_huge := by linarith
  have hstep1 : circleIntegral (fun w => w ^ (n - 1) * g w) 0 r =
      circleIntegral (fun w => w ^ (n - 1) * g w) 0 R_huge := by
    refine circleIntegral_eq_of_differentiableOn hr₀_lt_r hRh_r0 (by linarith) ?_
    intro w hw
    exact ((differentiableAt_id.pow (n - 1)).mul (hg_diff.differentiableAt (hU_open.mem_nhds hw))).differentiableWithinAt
  have hstep2 : circleIntegral (fun w => w ^ (n - 1) * g w) 0 R_huge =
      circleIntegral FQ 0 R_huge := by
    let H : ℂ → ℂ := fun w => w ^ (n - 1) * g w
    have hH_diff : DifferentiableOn ℂ H U := fun w hw =>
      ((differentiableAt_id.pow (n - 1)).mul (hg_diff.differentiableAt (hU_open.mem_nhds hw))).differentiableWithinAt
    let α : ℝ → ℂ := fun θ => (R_huge : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let α' : ℝ → ℂ := fun θ => (R_huge : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I
    let β : ℝ → ℂ := fun θ => psi n Q (α θ)
    let β' : ℝ → ℂ := fun θ => deriv (psi n Q) (α θ) * α' θ
    have hα_norm : ∀ θ : ℝ, ‖α θ‖ = R_huge := fun θ => by
      simp [α, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ R_huge),
        Complex.norm_exp_ofReal_mul_I]
    have hα_d : ∀ θ : ℝ, HasDerivAt α (α' θ) θ := fun θ => by
      have hd := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)
      exact (hd.const_mul (R_huge : ℂ)).congr_deriv (by simp [α']; ring)
    have hβ_d : ∀ θ : ℝ, HasDerivAt β (β' θ) θ := fun θ => by
      have hgt : R0 n Q - 1 < ‖α θ‖ := by rw [hα_norm θ]; linarith
      have hpsi_d := (differentiableAt_psi (by omega) hQ hdQ hgt).hasDerivAt
      have hcomp := (hpsi_d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ (hα_d θ)
      exact hcomp.congr_deriv (by
        change (ContinuousLinearMap.toSpanSingleton ℂ (deriv (psi n Q) (α θ))) (α' θ) = _
        simp [ContinuousLinearMap.toSpanSingleton_apply, β', mul_comm])
    have hβ'_cont : Continuous β' := by
      have hopen_psi : IsOpen {z : ℂ | R0 n Q - 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hpsi_diff : DifferentiableOn ℂ (psi n Q) {z : ℂ | R0 n Q - 1 < ‖z‖} :=
        fun z hz => (differentiableAt_psi (by omega) hQ hdQ hz).differentiableWithinAt
      have hderiv_cont : ContinuousOn (deriv (psi n Q)) {z : ℂ | R0 n Q - 1 < ‖z‖} :=
        (hpsi_diff.deriv hopen_psi).continuousOn
      exact (hderiv_cont.comp_continuous (by fun_prop : Continuous α)
        (fun θ => by show R0 n Q - 1 < ‖α θ‖; rw [hα_norm θ]; linarith)).mul (by fun_prop)
    have hhom := integral_linear_homotopy_eq hU_open hH_diff hα_d (by fun_prop) hβ_d hβ'_cont
      (by simp [α, Complex.exp_two_pi_mul_I]) (by simp [β, α, Complex.exp_two_pi_mul_I])
      (fun s hs θ _ => by
        show r₀ < ‖((1 - s : ℝ) : ℂ) * α θ + (s : ℂ) * β θ‖
        have hrewrite : ((1 - s : ℝ) : ℂ) * α θ + (s : ℂ) * β θ =
            α θ + (s : ℂ) * (psi n Q (α θ) - α θ) := by
          simp only [β]; push_cast; ring
        rw [hrewrite]
        have hsub_le : ‖psi n Q (α θ) - α θ‖ ≤ B_psi :=
          psi_sub_id_le hn2 hQ hdQ (by rw [hα_norm θ]; linarith)
        have h1 : ‖α θ‖ - ‖(s : ℂ) * (psi n Q (α θ) - α θ)‖ ≤
            ‖α θ + (s : ℂ) * (psi n Q (α θ) - α θ)‖ := by
          simpa [sub_eq_add_neg] using norm_sub_norm_le (α θ) (-((s : ℂ) * (psi n Q (α θ) - α θ)))
        rw [hα_norm θ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at h1
        have h2 : s * ‖psi n Q (α θ) - α θ‖ ≤ B_psi := by
          have hBnn : 0 ≤ B_psi := by dsimp [B_psi]; linarith
          calc s * ‖psi n Q (α θ) - α θ‖ ≤ 1 * B_psi :=
                mul_le_mul hs.2 hsub_le (norm_nonneg _) zero_le_one
            _ = B_psi := one_mul _
        linarith)
    have harcsin_half : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have halg : ∀ θ : ℝ, H (β θ) * β' θ = FQ (α θ) * α' θ := by
      intro θ
      let z := α θ
      have hz_norm : ‖z‖ = R_huge := hα_norm θ
      have hz_gt : R0 n Q - 1 < ‖z‖ := by linarith
      have hpsi_ge : R_big ≤ ‖psi n Q z‖ := by
        have hsub_le : ‖psi n Q z - z‖ ≤ B_psi := psi_sub_id_le hn2 hQ hdQ (by linarith)
        have h1 := norm_sub_norm_le z (psi n Q z); rw [norm_sub_rev] at h1; linarith
      have hderiv_inv : deriv Φ (psi n Q z) = (deriv (psi n Q) z)⁻¹ := by
        have hopen_z : IsOpen {u : ℂ | R_big < ‖u‖} := isOpen_lt continuous_const continuous_norm
        have hz_gt_Rbig : R_big < ‖z‖ := by linarith
        have hcomp_eq : (fun u => Φ (psi n Q u)) =ᶠ[𝓝 z] id := by
          filter_upwards [hopen_z.mem_nhds hz_gt_Rbig] with u hu
          exact hΦ_left u hu.le
        have hpsi_U : psi n Q z ∈ U := by show r₀ < ‖psi n Q z‖; linarith
        have hd_Φ := (hΦ_diff.differentiableAt (hU_open.mem_nhds hpsi_U)).hasDerivAt
        have hd_psi := (differentiableAt_psi (by omega) hQ hdQ hz_gt).hasDerivAt
        have hmul1 : deriv Φ (psi n Q z) * deriv (psi n Q) z = 1 :=
          (hd_Φ.comp z hd_psi).unique ((hasDerivAt_id z).congr_of_eventuallyEq hcomp_eq)
        exact eq_inv_of_mul_eq_one_left hmul1
      have hq_close : ‖qNorm n Q z - 1‖ < 1 / 4 := by
        calc ‖qNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qNorm_sub_one_le (by omega) hQ hdQ (by linarith)
          _ < 1 / 4 := by rw [div_lt_iff₀ (by linarith : 0 < ‖z‖)]; linarith
      have hqd_close : ‖qDerivNorm n Q z - 1‖ < 1 / 4 := by
        calc ‖qDerivNorm n Q z - 1‖ ≤ (R0 n Q - 2) / ‖z‖ := qDerivNorm_sub_one_le hn2 hQ hdQ (by linarith)
          _ < 1 / 4 := by rw [div_lt_iff₀ (by linarith : 0 < ‖z‖)]; linarith
      have hq_ne : qNorm n Q z ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (by linarith))
      have hqd_ne : qDerivNorm n Q z ≠ 0 := Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_lt_one (by linarith))
      have harg_small : ∀ w : ℂ, ‖w - 1‖ < 1 / 4 → |(Complex.log w).im| < Real.pi / 4 := by
        intro w hw
        rw [Complex.log_im]
        have hre_sub : |w.re - 1| < 1 / 4 := by
          have := Complex.abs_re_le_norm (w - 1); simp at this; linarith
        have him_sub : |w.im| < 1 / 4 := by
          have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
        have hre_pos : 0 < w.re := by linarith [(abs_lt.mp hre_sub).1]
        rw [Complex.arg_of_re_nonneg hre_pos.le]
        have hnorm_ge : 3 / 4 < ‖w‖ := by
          have := Complex.re_le_norm w; linarith [(abs_lt.mp hre_sub).1]
        have hratio : |w.im / ‖w‖| < 1 / 2 := by
          rw [abs_div, abs_of_pos (by linarith : 0 < ‖w‖), div_lt_iff₀ (by linarith : 0 < ‖w‖)]
          linarith
        have harc_le : |Real.arcsin (w.im / ‖w‖)| < Real.pi / 6 := by
          rw [abs_lt]
          have h1 := abs_lt.mp hratio
          constructor
          · have : -(Real.pi / 6) = Real.arcsin (-(1 / 2)) := by rw [Real.arcsin_neg, harcsin_half]
            rw [this]
            exact Real.arcsin_lt_arcsin (by norm_num) h1.1 (by linarith)
          · rw [← harcsin_half]
            exact Real.arcsin_lt_arcsin (by linarith) h1.2 (by norm_num)
        linarith [Real.pi_pos]
      have him_q : |(Complex.log (qNorm n Q z)).im| < Real.pi / 4 := harg_small _ hq_close
      have him_qd : |(Complex.log (qDerivNorm n Q z)).im| < Real.pi / 4 := harg_small _ hqd_close
      have hderiv_exp : deriv Φ (psi n Q z) =
          Complex.exp (-Complex.log (qDerivNorm n Q z) +
            ((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) := by
        rw [hderiv_inv, (hasDerivAt_psi hn2 hQ hdQ hz_gt).deriv,
          Complex.cpow_def_of_ne_zero hq_ne, Complex.exp_add, Complex.exp_neg,
          Complex.exp_log hqd_ne, mul_inv, ← Complex.exp_neg]
        congr 2; ring
      have him_comb : |(-Complex.log (qDerivNorm n Q z) +
          ((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)).im| < Real.pi := by
        have hreal_c : ((1 : ℂ) - 1 / (n : ℂ)) = (((1 : ℝ) - 1 / (n : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hreal_c, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        have hc_nn : 0 ≤ (1 : ℝ) - 1 / (n : ℝ) := by
          have : (1 : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact Nat.one_le_cast.mpr (by omega)
          linarith
        have hc_le1 : (1 : ℝ) - 1 / (n : ℝ) ≤ 1 := by
          have : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
          linarith
        calc |-(Complex.log (qDerivNorm n Q z)).im +
              ((1 : ℝ) - 1 / (n : ℝ)) * (Complex.log (qNorm n Q z)).im|
            ≤ |-(Complex.log (qDerivNorm n Q z)).im| +
              |((1 : ℝ) - 1 / (n : ℝ)) * (Complex.log (qNorm n Q z)).im| := abs_add_le _ _
          _ = |(Complex.log (qDerivNorm n Q z)).im| +
              ((1 : ℝ) - 1 / (n : ℝ)) * |(Complex.log (qNorm n Q z)).im| := by
              rw [abs_neg, abs_mul, abs_of_nonneg hc_nn]
          _ ≤ |(Complex.log (qDerivNorm n Q z)).im| + 1 * |(Complex.log (qNorm n Q z)).im| := by gcongr
          _ < Real.pi / 4 + Real.pi / 4 := by linarith
          _ < Real.pi := by linarith [Real.pi_pos]
      have hlog_eq : Complex.log (deriv Φ (psi n Q z)) =
          -Complex.log (qDerivNorm n Q z) +
            ((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z) := by
        rw [hderiv_exp]
        have hb := abs_lt.mp him_comb
        exact Complex.log_exp hb.1 hb.2.le
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpsi_pow : (psi n Q z) ^ (n - 1) =
          z ^ (n - 1) * Complex.exp (((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) := by
        unfold psi
        rw [mul_pow, Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
        congr 2
        have hsub : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub]; field_simp [hn0]
      have h_g_eq : g (psi n Q z) =
          Complex.exp ((-Complex.log (qDerivNorm n Q z) +
            ((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) / 2) := by
        rw [hg_log _ hpsi_ge, hlog_eq]
      have h_psi'_eq : deriv (psi n Q) z =
          Complex.exp (Complex.log (qDerivNorm n Q z)) *
          Complex.exp (-(((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z))) := by
        rw [(hasDerivAt_psi hn2 hQ hdQ hz_gt).deriv, Complex.exp_log hqd_ne,
          Complex.cpow_def_of_ne_zero hq_ne]
        congr 2; ring
      have hFQ_eq : FQ z = z ^ (n - 1) *
          Complex.exp (Complex.log (qNorm n Q z) * ((1 - 1 / (n : ℂ)) / 2)) *
          Complex.exp (Complex.log (qDerivNorm n Q z) * (1 / 2 : ℂ)) := by
        simp only [FQ, Complex.cpow_def_of_ne_zero hq_ne, Complex.cpow_def_of_ne_zero hqd_ne]
      change (psi n Q z) ^ (n - 1) * g (psi n Q z) * (deriv (psi n Q) z * α' θ) = FQ z * α' θ
      rw [hpsi_pow, h_g_eq, h_psi'_eq, hFQ_eq]
      have hexp_comb :
          Complex.exp (((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) *
          Complex.exp ((-Complex.log (qDerivNorm n Q z) +
            ((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) / 2) *
          (Complex.exp (Complex.log (qDerivNorm n Q z)) *
            Complex.exp (-(((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)))) =
          Complex.exp (Complex.log (qNorm n Q z) * ((1 - 1 / (n : ℂ)) / 2)) *
          Complex.exp (Complex.log (qDerivNorm n Q z) * (1 / 2 : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      calc z ^ (n - 1) * Complex.exp (((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) *
            Complex.exp ((-Complex.log (qDerivNorm n Q z) +
              ((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) / 2) *
            (Complex.exp (Complex.log (qDerivNorm n Q z)) *
              Complex.exp (-(((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z))) * α' θ)
          = z ^ (n - 1) *
            (Complex.exp (((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) *
             Complex.exp ((-Complex.log (qDerivNorm n Q z) +
               ((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z)) / 2) *
             (Complex.exp (Complex.log (qDerivNorm n Q z)) *
               Complex.exp (-(((1 : ℂ) - 1 / (n : ℂ)) * Complex.log (qNorm n Q z))))) * α' θ := by ring
        _ = z ^ (n - 1) *
            (Complex.exp (Complex.log (qNorm n Q z) * ((1 - 1 / (n : ℂ)) / 2)) *
             Complex.exp (Complex.log (qDerivNorm n Q z) * (1 / 2 : ℂ))) * α' θ := by rw [hexp_comb]
        _ = z ^ (n - 1) *
            Complex.exp (Complex.log (qNorm n Q z) * ((1 - 1 / (n : ℂ)) / 2)) *
            Complex.exp (Complex.log (qDerivNorm n Q z) * (1 / 2 : ℂ)) * α' θ := by ring
    unfold circleIntegral
    have h1 : ∀ θ : ℝ, deriv (circleMap 0 R_huge) θ • H (circleMap 0 R_huge θ) = H (α θ) * α' θ := by
      intro θ; simp [circleMap, α, α', deriv_circleMap, smul_eq_mul, mul_comm, mul_assoc]
    have h2 : ∀ θ : ℝ, deriv (circleMap 0 R_huge) θ • FQ (circleMap 0 R_huge θ) = FQ (α θ) * α' θ := by
      intro θ; simp [circleMap, α, α', deriv_circleMap, smul_eq_mul, mul_comm, mul_assoc]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 R_huge) θ • H (circleMap 0 R_huge θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 R_huge) θ • FQ (circleMap 0 R_huge θ)
    simp_rw [h1, h2]
    rw [hhom]
    exact intervalIntegral.integral_congr fun θ _ => halg θ
  have hstep3 : circleIntegral FQ 0 R_huge = circleIntegral FQ 0 (R0 n Q) := by
    refine circleIntegral_eq_of_differentiableOn (a := R0 n Q - 1)
      (by linarith) (by linarith) (by linarith) ?_
    intro z hz
    change R0 n Q - 1 < ‖z‖ at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    have h1 : DifferentiableAt ℂ (fun u : ℂ => u ^ (n - 1)) z := differentiableAt_id.pow (n - 1)
    have h2 : DifferentiableAt ℂ (fun u => (qNorm n Q u) ^ ((1 - 1 / (n : ℂ)) / 2)) z :=
      ((differentiableAt_qNorm hz0).hasDerivAt.cpow_const
        (qNorm_mem_slitPlane (by omega) hQ hdQ hz)).differentiableAt
    have h3 : DifferentiableAt ℂ (fun u => (qDerivNorm n Q u) ^ (1 / 2 : ℂ)) z :=
      ((differentiableAt_qDerivNorm (by omega) hz0).hasDerivAt.cpow_const
        (qDerivNorm_mem_slitPlane hn2 hQ hdQ hz)).differentiableAt
    exact ((h1.mul h2).mul h3).differentiableWithinAt
  rw [hstep1, hstep2, hstep3]

theorem main_H1 :
    ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
      ∀ r : ℝ, 1 < r →
        ENNReal.ofReal (2 * Real.pi * (1 + (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
          (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
          (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
          (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2 /
          r ^ (2 * n))) ≤
        Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)) := by
  intro n hn Q hQ hdQ hcrit r hr
  have hn2 : 2 ≤ n := by omega
  have hr_pos : 0 < r := by linarith
  let r₀ : ℝ := (1 + r) / 2
  have hr₀ : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt_r : r₀ < r := by dsimp [r₀]; linarith
  obtain ⟨Φ, R_big, _, hRbig_r0, hΦ_diff, hΦ_Q, hΦ_inj, hΦ_left, hΦ_d_half, hΦ_d_tend⟩ :=
    exists_exterior_conformal_map hn2 hQ hdQ hcrit hr₀
  obtain ⟨g, hg_diff, hg_sq, hg_log, hg_tend⟩ :=
    exists_sqrt_deriv hn2 hr₀ hRbig_r0 hΦ_diff hΦ_Q hΦ_d_half hΦ_d_tend
  let U : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hI0 := circleIntegral_g_div_w hr₀ hr₀_lt_r hg_diff hg_tend
  have hIn := circleIntegral_w_pow_g_eq hn2 hQ hdQ hr₀ hr₀_lt_r hRbig_r0 hΦ_diff hΦ_left hg_diff hg_log
  let FQ : ℂ → ℂ := fun z => z ^ (n - 1) *
    (qNorm n Q z) ^ ((1 - 1 / (n : ℂ)) / 2) *
    (qDerivNorm n Q z) ^ (1 / 2 : ℂ)
  let h : ℝ → ℂ := fun θ => g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hh_cont : Continuous h :=
    hg_diff.continuousOn.comp_continuous (by fun_prop) (fun θ => by
      show r₀ < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr₀_lt_r)
  have hbessel := bessel_two_terms (by omega : 1 ≤ n) hh_cont
  have hc0_eq : (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ) = 1 := by
    have hci : circleIntegral (fun w => w⁻¹ * g w) 0 r =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ := by
      unfold circleIntegral
      have hpt : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
          ((circleMap 0 r θ)⁻¹ * g (circleMap 0 r θ)) = Complex.I * h θ := by
        intro θ
        have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
        simp only [circleMap, zero_add, deriv_circleMap, smul_eq_mul, h]
        calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
                g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              (Complex.I * g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by ring
          _ = Complex.I * g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              rw [mul_inv_cancel₀ hne, one_mul]
      simp_rw [hpt]
      exact intervalIntegral.integral_const_mul _ _
    rw [hI0] at hci
    have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ) = 2 * Real.pi := by
      have : Complex.I * (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ) = Complex.I * (2 * Real.pi) := by
        rw [← hci]; ring
      exact mul_left_cancel₀ Complex.I_ne_zero this
    rw [hint_eq]
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    exact inv_mul_cancel₀ hpi_ne
  have hcn_norm : ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      (‖circleIntegral FQ 0 (R0 n Q)‖ / (2 * Real.pi)) ^ 2 / r ^ (2 * n) := by
    have hci : circleIntegral (fun w => w ^ (n - 1) * g w) 0 r =
        Complex.I * (r : ℂ) ^ n * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
      unfold circleIntegral
      have hpt : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
          ((circleMap 0 r θ) ^ (n - 1) * g (circleMap 0 r θ)) =
          Complex.I * (r : ℂ) ^ n * (h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) := by
        intro θ
        simp only [circleMap, zero_add, deriv_circleMap, smul_eq_mul, h]
        have hpow_r : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n - 1) =
            (r : ℂ) ^ n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega), mul_pow, ← Complex.exp_nat_mul]
          congr 2; ring
        calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n - 1) *
                g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = Complex.I *
              (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n - 1)) *
              g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
          _ = Complex.I * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) *
              g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by rw [hpow_r]
          _ = Complex.I * (r : ℂ) ^ n *
              (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      simp_rw [hpt]
      exact intervalIntegral.integral_const_mul _ _
    rw [hIn] at hci
    set Ival : ℝ := ‖∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖
    have hnorm_ci : ‖circleIntegral FQ 0 (R0 n Q)‖ = r ^ n * Ival := by
      rw [hci, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_ci, norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]]
    have hrn_ne : r ^ n ≠ 0 := pow_ne_zero n hr_pos.ne'
    have hr2n : r ^ (2 * n) = (r ^ n) ^ 2 := by rw [pow_mul']
    rw [hr2n]
    field_simp [hrn_ne, (by positivity : (0 : ℝ) < 2 * Real.pi).ne']
    rfl
  have hh_sq : ∀ θ : ℝ, ‖h θ‖ ^ 2 = ‖deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := by
    intro θ
    have hmem : r₀ < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr₀_lt_r
    rw [← norm_pow, hg_sq _ hmem]
  rw [hc0_eq, norm_one, one_pow, hcn_norm] at hbessel
  simp_rw [hh_sq] at hbessel
  let Qr : ℂ[X] := C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)
  let γ : ℝ → ℂ := fun θ => ((r : ℂ)⁻¹) * Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let γ' : ℝ → ℂ := fun θ =>
    deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (γ' θ) θ := by
    intro θ
    have hmem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U := by
      show r₀ < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr₀_lt_r
    have hd_exp : HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
      have hd := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)
      exact (hd.const_mul (r : ℂ)).congr_deriv (by ring)
    have hd_Φ := (hΦ_diff.differentiableAt (hU_open.mem_nhds hmem)).hasDerivAt
    have hcomp := (hd_Φ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hd_exp
    have hmul := hcomp.const_mul ((r : ℂ)⁻¹)
    refine hmul.congr_deriv ?_
    change (r : ℂ)⁻¹ * ((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) = γ' θ
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, γ']
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hrC]
  have hγ'_norm : ∀ θ : ℝ, ‖γ' θ‖ = ‖deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := fun θ => by
    simp [γ', Complex.norm_exp_ofReal_mul_I]
  have hγ'_cont : Continuous γ' :=
    ((hΦ_diff.deriv hU_open).continuousOn.comp_continuous (by fun_prop) (fun θ => by
      show r₀ < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr₀_lt_r)).mul (by fun_prop) |>.mul continuous_const
  have hγ_mem_lemn : ∀ θ : ℝ, γ θ ∈ Erdos114.lemniscate Qr := by
    intro θ
    change ‖Qr.eval (γ θ)‖ = 1
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hmem : r₀ < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr₀_lt_r
    have heval : Qr.eval (γ θ) = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
      simp only [Qr, γ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_X, mul_inv_cancel_left₀ hrC, hΦ_Q _ hmem, mul_pow,
        ← Complex.exp_nat_mul]
      rw [inv_mul_cancel_left₀ (pow_ne_zero n hrC)]
      congr 1; ring
    rw [heval]
    have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hε_lemn : ∀ ε : ℝ, 0 < ε → ε < Real.pi →
      ENNReal.ofReal (∫ θ in ε..(2 * Real.pi - ε),
        ‖deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
      Erdos114.lemniscateLength Qr := by
    intro ε hε hεpi
    have hle : ε ≤ 2 * Real.pi - ε := by linarith
    have hinj : InjOn γ (Icc ε (2 * Real.pi - ε)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hΦ_eq : Φ ((r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) =
          Φ ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) :=
        mul_left_cancel₀ (inv_ne_zero hrC) heq
      have hmem₁ : r₀ < ‖(r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₀_lt_r
      have hmem₂ : r₀ < ‖(r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₀_lt_r
      have harg_eq : (r : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) =
          (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) := hΦ_inj hmem₁ hmem₂ hΦ_eq
      have hexp_eq : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
        mul_left_cancel₀ hrC harg_eq
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      obtain ⟨k, hk⟩ := hexp_eq
      have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
        have h1 : ((θ₁ : ℂ) - (θ₂ : ℂ) - (k : ℂ) * (2 * Real.pi : ℂ)) * Complex.I = 0 := by
          linear_combination hk
        have h2 : (θ₁ : ℂ) - (θ₂ : ℂ) - (k : ℂ) * (2 * Real.pi : ℂ) = 0 :=
          (mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero
        have h3 := congrArg Complex.re h2
        simp at h3
        linarith
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have hdiff : |θ₁ - θ₂| = |(k : ℝ)| * (2 * Real.pi) := by
          rw [hreal, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hlt2pi : |θ₁ - θ₂| < 2 * Real.pi := by
          rw [abs_lt]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
        nlinarith [Real.pi_pos]
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at hreal
      exact hreal
    have hhaus := ofReal_integral_le_hausdorffMeasure_one_image_Icc hle
      (fun θ _ => hγ_deriv θ) hγ'_cont.continuousOn hinj
    simp_rw [hγ'_norm] at hhaus
    calc ENNReal.ofReal (∫ θ in ε..(2 * Real.pi - ε),
            ‖deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
        ≤ (μH[1] : Measure ℂ) (γ '' Icc ε (2 * Real.pi - ε)) := hhaus
      _ ≤ (μH[1] : Measure ℂ) (Erdos114.lemniscate Qr) :=
          measure_mono (by rintro _ ⟨θ, _, rfl⟩; exact hγ_mem_lemn θ)
      _ = Erdos114.lemniscateLength Qr := rfl
  have hfull_lemn : ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) ≤
      Erdos114.lemniscateLength Qr := by
    let f : ℝ → ℝ := fun θ => ‖deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
    have hf_cont : Continuous f := by
      have : f = fun θ => ‖γ' θ‖ := funext fun θ => (hγ'_norm θ).symm
      rw [this]; exact hγ'_cont.norm
    have htend : Tendsto (fun ε : ℝ => ENNReal.ofReal (∫ θ in ε..(2 * Real.pi - ε), f θ))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ))) := by
      have hcont_int : Continuous (fun ε : ℝ => ∫ θ in ε..(2 * Real.pi - ε), f θ) := by
        have h1 : ∀ ε : ℝ, (∫ θ in ε..(2 * Real.pi - ε), f θ) =
            (∫ θ in (0 : ℝ)..(2 * Real.pi - ε), f θ) - (∫ θ in (0 : ℝ)..ε, f θ) := fun ε => by
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable (μ := volume) 0 ε)
            (hf_cont.intervalIntegrable (μ := volume) ε (2 * Real.pi - ε))
          linarith
        simp_rw [h1]
        exact (intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0 |>.comp
          (continuous_const.sub continuous_id)).sub
          (intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0)
      have h0 : (∫ θ in (0 : ℝ)..(2 * Real.pi - 0), f θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by simp
      rw [← h0]
      exact (ENNReal.continuous_ofReal.comp hcont_int).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos)] with ε hε0 hεpi
      exact hε_lemn ε hε0 hεpi)
  exact le_trans (ENNReal.ofReal_le_ofReal hbessel) hfull_lemn

end
end OMA.Erdos114ExteriorParseval

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.Erdos114ExteriorParseval.main_H1
