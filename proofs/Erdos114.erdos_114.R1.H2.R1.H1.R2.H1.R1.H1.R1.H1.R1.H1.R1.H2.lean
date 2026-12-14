import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2:
Weighted exterior Parseval lower bound at k = 1 (`lem:exterior-coefficients` at k = 1).
-/

namespace OMA.Erdos114ExteriorCoeffK1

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


private lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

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
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt
  push_cast
  ring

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
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' ((Finset.range (M + 1)).image (gridPt a b M) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    have hsub : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hsub
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

private lemma le_hausdorffMeasure_one_image_Icc {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, ENNReal.ofReal_zero]
    exact bot_le
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
        (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
      · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
        exact hlb
      · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
        · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
        · rw [max_eq_right (le_of_lt hpos)]
          have hm := hmvt x hx y hy
          have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
              ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
            rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hdiff_le
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
        ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
            max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
            le_max_right _ _
          nlinarith
      _ = ∑ j ∈ Finset.range M,
            ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
      _ ≤ ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
  by_cases htop : (μH[1] : Measure ℂ) (γ '' Icc a b) = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := happrox _ hε
    rw [ENNReal.ofReal_le_iff_le_toReal htop] at hlb
    have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
    linarith

-- Section 2: Model petal parameterization for z^n - 1

private lemma hausdorffMeasure_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (finite_singleton _)]
    exact bot_le
  have happrox : ∀ ε > 0,
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hderiv_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv γ t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        rw [(hderiv t (hsub ht)).deriv]
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have hlip : LipschitzOnWith (Real.toNNReal (‖γ' t₀‖ + ε)) γ (Icc t₀ t₁) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal _ (by linarith [norm_nonneg (γ' t₀)])]
        exact (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv t (hsub ht)).differentiableAt) hderiv_bound hy hx
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, hlen] at h1
      have hcoe : ((Real.toNNReal (‖γ' t₀‖ + ε) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖γ' t₀‖ + ε) := rfl
      rw [hcoe, ← ENNReal.ofReal_mul (by linarith [norm_nonneg (γ' t₀)])] at h1
      exact h1
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_ge : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        linarith
      have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1 hdiff_ge
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    calc ∑ j ∈ Finset.range M,
            (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ ∑ j ∈ Finset.range M,
            ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
          Finset.sum_le_sum fun j hj => hcell j hj
      _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
            (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg (by linarith [norm_nonneg (γ' (gridPt a b M j))]) (le_of_lt hstep_pos)
      _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint_grid]
          have h1 : ∑ j ∈ Finset.range M,
              (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
              2 * ε * (b - a) =
              ∑ j ∈ Finset.range M,
                ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                  2 * ε * ((b - a) / (M : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
          rw [h1]
          refine Finset.sum_le_sum fun j hj => ?_
          have hr := hriem j hj
          nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
  have hub := happrox _ hε
  rw [← ENNReal.ofReal_toReal hfin] at hub
  have hle := (ENNReal.ofReal_le_ofReal_iff (by
    have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
    nlinarith)).mp hub
  have hcancel : 2 * (η / (2 * (b - a))) * (b - a) = η := by
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]
  linarith

private lemma hausdorffMeasure_one_image_Icc_eq {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ∫⁻ t in Icc a b, ENNReal.ofReal ‖γ' t‖ := by
  have heq : (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) :=
    le_antisymm (hausdorffMeasure_one_image_Icc_le hab hinj hderiv hcont')
      (le_hausdorffMeasure_one_image_Icc hab hinj hderiv hcont')
  rw [heq, intervalIntegral.integral_of_le hab]
  have hint : IntegrableOn (fun t => ‖γ' t‖) (Ioc a b) volume :=
    (hcont'.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => norm_nonneg _)]
  exact setLIntegral_congr Ioc_ae_eq_Icc

private lemma hausdorffMeasure_one_image_Ioo_eq {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Ioo a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Ioo a b)) :
    MeasurableSet (γ '' Ioo a b) ∧
    (μH[1] : Measure ℂ) (γ '' Ioo a b) = ∫⁻ t in Ioo a b, ENNReal.ofReal ‖γ' t‖ := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hsub : ∀ k, Icc (c k) (d k) ⊆ Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by positivity)
    exact ⟨lt_of_lt_of_le (by linarith [ht.1]) ht.1, lt_of_le_of_lt ht.2 (by linarith [ht.2])⟩
  have hcd : ∀ k, c k ≤ d k := by
    intro k
    have h1 : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 := by
      gcongr; linarith
    dsimp only [c, d]; linarith
  have hmono : Monotone (fun k => Icc (c k) (d k)) := by
    intro j k hjk t ht
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / ((j : ℝ) + 3) := by
      gcongr
    exact ⟨by dsimp only [c] at *; linarith [ht.1], by dsimp only [d] at *; linarith [ht.2]⟩
  have hunion : (⋃ k : ℕ, Icc (c k) (d k)) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht => ?_
    rw [mem_iUnion]
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    refine ⟨k, ?_, ?_⟩
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [c]
      linarith [min_le_left (t - a) (b - t)]
    · have hlt : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hmin).mp hk
        nlinarith
      dsimp only [d]
      linarith [min_le_right (t - a) (b - t)]
  have himg_union : γ '' Ioo a b = ⋃ k : ℕ, γ '' Icc (c k) (d k) := by
    rw [← hunion, image_iUnion]
  have hmeas : MeasurableSet (γ '' Ioo a b) := by
    rw [himg_union]
    refine MeasurableSet.iUnion fun k => ?_
    have hcont_k : ContinuousOn γ (Icc (c k) (d k)) :=
      fun t ht => (hderiv t (hsub k ht)).continuousAt.continuousWithinAt
    exact (isCompact_Icc.image_of_continuousOn hcont_k).isClosed.measurableSet
  refine ⟨hmeas, ?_⟩
  have hmono_img : Monotone (fun k => γ '' Icc (c k) (d k)) :=
    fun j k hjk => image_mono (hmono hjk)
  rw [himg_union, hmono_img.measure_iUnion]
  have hstep : ∀ k, (μH[1] : Measure ℂ) (γ '' Icc (c k) (d k)) =
      ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ := fun k =>
    hausdorffMeasure_one_image_Icc_eq (hcd k) (hinj.mono (hsub k))
      (fun t ht => hderiv t (hsub k ht)) (hcont'.mono (hsub k))
  simp_rw [hstep]
  have hlint_eq : ∀ k, ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal ‖γ' t‖ =
      ∫⁻ t : ℝ, (Icc (c k) (d k)).indicator (fun s => ENNReal.ofReal ‖γ' s‖) t :=
    fun k => (lintegral_indicator measurableSet_Icc _).symm
  simp_rw [hlint_eq]
  rw [← lintegral_iSup']
  · rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      have ht' := hunion ▸ ht
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp ht'
      refine le_antisymm ?_ (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
      refine iSup_le fun k => ?_
      by_cases hk : t ∈ Icc (c k) (d k)
      · rw [indicator_of_mem hk]
      · rw [indicator_of_notMem hk]; exact bot_le
    · rw [indicator_of_notMem ht]
      refine le_antisymm (iSup_le fun k => ?_) bot_le
      have hnot : t ∉ Icc (c k) (d k) := fun hk => ht (hsub k hk)
      rw [indicator_of_notMem hnot]
  · intro k
    have hcont_k : ContinuousOn (fun s => ENNReal.ofReal ‖γ' s‖) (Icc (c k) (d k)) :=
      ENNReal.continuous_ofReal.comp_continuousOn (hcont'.norm.mono (hsub k))
    exact (aemeasurable_indicator_iff measurableSet_Icc).mpr (hcont_k.aemeasurable measurableSet_Icc)
  · exact ae_of_all _ fun t j k hjk =>
      indicator_le_indicator_of_subset (hmono hjk) (fun _ => bot_le) t

-- Section 2: 1D Crofton formula for C1 curves

private lemma integral_abs_sin_sub (α : ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α]
  simp only [sub_zero]
  have hper : Function.Periodic (fun u : ℝ => |Real.sin u|) Real.pi := by
    intro u
    simp [Real.sin_add_pi]
  have hshift := hper.intervalIntegral_add_eq (α - Real.pi) 0
  have h1 : α - Real.pi + Real.pi = α := by ring
  have h2 : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [h1, h2] at hshift
  rw [hshift]
  have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi, |Real.sin u| = Real.sin u := by
    intro u hu
    rw [Set.uIcc_of_le Real.pi_pos.le] at hu
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
  rw [intervalIntegral.integral_congr hcongr, integral_sin]
  simp
  norm_num

private lemma im_exp_neg_mul (θ : ℝ) (w : ℂ) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * w).im = ‖w‖ * Real.sin (Complex.arg w - θ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [show Complex.exp (-(θ : ℂ) * Complex.I) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp ((Complex.arg w - θ : ℝ) * Complex.I) by
    push_cast
    rw [sub_mul, Complex.exp_sub, neg_mul, Complex.exp_neg]
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma lintegral_abs_im_exp_neg_mul (w : ℂ) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ENNReal.ofReal (2 * ‖w‖) := by
  have hpt : ∀ θ : ℝ, |(Complex.exp (-(θ : ℂ) * Complex.I) * w).im| =
      ‖w‖ * |Real.sin (Complex.arg w - θ)| := by
    intro θ
    rw [im_exp_neg_mul, abs_mul, abs_of_nonneg (norm_nonneg w)]
  simp_rw [hpt]
  have hcont : Continuous (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs
  have hint : IntegrableOn (fun θ : ℝ => ‖w‖ * |Real.sin (Complex.arg w - θ)|) (Set.Ioo 0 Real.pi) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun θ => by positivity)]
  rw [MeasureTheory.integral_const_mul, integral_abs_sin_sub, mul_comm]

private lemma det_smulRight_real (a : ℝ) :
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a).det = a := by
  rw [ContinuousLinearMap.det]
  have hlm : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) : ℝ →ₗ[ℝ] ℝ) =
      a • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [hlm, LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]


private noncomputable def complexMulEquiv (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 c hc)).restrictScalars ℝ

private lemma hasStrictFDerivAt_of_complex_hasStrictDerivAt {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasStrictDerivAt f f' z) (hne : f' ≠ 0) :
    HasStrictFDerivAt f (complexMulEquiv f' hne : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasStrictFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) z :=
    hf.hasStrictFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [complexMulEquiv, mul_comm]

private lemma poly_derivative_ne_zero {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) : Q.derivative ≠ 0 := by
  intro h0
  have hsub : n - 1 + 1 = n := by omega
  have hc : (derivative Q).coeff (n - 1) = (n : ℂ) := by
    have h1 : (derivative Q).coeff (n - 1) = Q.coeff n * (n : ℂ) := by
      rw [Polynomial.coeff_derivative, hsub]
      have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hsub
      rw [hcast]
    rw [h1, ← hQd, hQm.coeff_natDegree, one_mul]
  rw [h0, Polynomial.coeff_zero] at hc
  exact Nat.cast_ne_zero.mpr (by omega) hc.symm

private lemma poly_norm_bound_of_eval_le {Q : ℂ[X]} (hQm : Q.Monic) (hQd : 1 ≤ Q.natDegree)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖Q.eval z‖ ≤ M → ‖z‖ ≤ R := by
  set n := Q.natDegree
  set K := ∑ k ∈ Finset.range n, ‖Q.coeff k‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (M + K + 1), by positivity, fun z hz => ?_⟩
  by_contra hgt
  push Not at hgt
  have hz1 : 1 ≤ ‖z‖ := le_of_lt ((le_max_left _ _).trans_lt hgt)
  have hzMK : M + K + 1 < ‖z‖ := (le_max_right _ _).trans_lt hgt
  have hsum : Q.eval z = z ^ n + ∑ k ∈ Finset.range n, Q.coeff k * z ^ k := by
    have h := congr_arg (Polynomial.eval z) hQm.as_sum
    simpa [n, Polynomial.eval_finsetSum] using h
  have hle : ‖z ^ n‖ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
    calc ‖z ^ n‖
        = ‖Q.eval z - ∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := by rw [hsum, add_sub_cancel_right]
      _ ≤ ‖Q.eval z‖ + ‖∑ k ∈ Finset.range n, Q.coeff k * z ^ k‖ := norm_sub_le _ _
      _ ≤ ‖Q.eval z‖ + ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ := by
          gcongr; exact norm_sum_le _ _
  have hterm : ∑ k ∈ Finset.range n, ‖Q.coeff k * z ^ k‖ ≤ K * ‖z‖ ^ (n - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
      (norm_nonneg _)
  have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (n - 1) := one_le_pow₀ hz1
  have hpow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  rw [norm_pow, hpow] at hle
  nlinarith

private lemma poly_roots_sub_C_nodup {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    (Q - C w).roots.Nodup ∧ (Q - C w).roots.card = n := by
  have hdeg : (Q - C w).natDegree = n := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hQd
    · rw [Polynomial.natDegree_C]; omega
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hcard : (Q - C w).roots.card = n := by
    rw [← hdeg]
    exact (IsAlgClosed.splits (Q - C w)).natDegree_eq_card_roots.symm
  refine ⟨?_, hcard⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra hgt
  push Not at hgt
  have hmul : 2 ≤ (Q - C w).rootMultiplicity z := hgt
  have hdvd : (X - C z) ^ 2 ∣ Q - C w :=
    (Polynomial.le_rootMultiplicity_iff hne).1 hmul
  obtain ⟨q, hq⟩ := hdvd
  have hqz : Q.eval z = w := by
    have h0 := congr_arg (Polynomial.eval z) hq
    simp at h0
    exact sub_eq_zero.mp h0
  have hd := congr_arg Polynomial.derivative hq
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    mul_one] at hd
  have hdz := congr_arg (Polynomial.eval z) hd
  simp at hdz
  exact hreg z hqz hdz

private lemma poly_regular_roots_equiv {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQd : Q.natDegree = n) {w : ℂ}
    (hreg : ∀ z : ℂ, Q.eval z = w → Q.derivative.eval z ≠ 0) :
    ∃ z : Fin n → ℂ, Function.Injective z ∧
      (∀ j, Q.eval (z j) = w) ∧
      (∀ u : ℂ, Q.eval u = w → ∃ j, z j = u) ∧
      ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
        ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
  obtain ⟨hnodup, hcard⟩ := poly_roots_sub_C_nodup hn hQd hreg
  have hne : Q - C w ≠ 0 := by
    intro h0
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard
    omega
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Q - C w).roots
  have hl' : (l : Multiset ℂ) = (Q - C w).roots := hl
  have hlen : l.length = n := by
    have : (l : Multiset ℂ).card = n := by rw [hl', hcard]
    simpa using this
  have hlnodup : l.Nodup := by
    rw [← Multiset.coe_nodup, hl']
    exact hnodup
  let z : Fin n → ℂ := fun j => l[j.1]'(by omega)
  have hofFn : (List.ofFn z : Multiset ℂ) = (Q - C w).roots := by
    rw [← hl']
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [z]
  have hinj : Function.Injective z := by
    intro i j hij
    have h1 : (⟨i.1, by omega⟩ : Fin l.length) = ⟨j.1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hlnodup hij
    exact Fin.ext (by simpa using congr_arg Fin.val h1)
  have heval : ∀ j, Q.eval (z j) = w := by
    intro j
    have hmem : z j ∈ (Q - C w).roots := by
      rw [← hofFn]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] at hmem
    exact hmem
  have hsurj : ∀ u : ℂ, Q.eval u = w → ∃ j, z j = u := by
    intro u hu
    have hmem : u ∈ (Q - C w).roots := by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu, sub_self]
    rw [← hofFn] at hmem
    exact List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
  have hsum : ((Q - C w).roots.map (fun u => (‖Q.derivative.eval u‖)⁻¹)).sum =
      ∑ j : Fin n, (‖Q.derivative.eval (z j)‖)⁻¹ := by
    rw [← hofFn]
    simp [List.map_ofFn, List.sum_ofFn]
  exact ⟨z, hinj, heval, hsurj, hsum⟩

private lemma poly_hasStrictDerivAt (Q : ℂ[X]) (z : ℂ) :
    HasStrictDerivAt (fun w : ℂ => Q.eval w) (Q.derivative.eval z) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := hp.add hq
    have hfun : (fun w : ℂ => (p + q).eval w) = (fun w : ℂ => p.eval w + q.eval w) := by
      ext w; exact Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact h
  | monomial k a =>
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasStrictDerivAt_pow k z
    have hmul := hpow.const_mul a
    have hfun : (fun w : ℂ => (monomial k a).eval w) = (fun w : ℂ => a * w ^ k) := by
      ext w; exact Polynomial.eval_monomial
    have hder : (derivative (monomial k a)).eval z = a * ((k : ℂ) * z ^ (k - 1)) := by
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      ring
    rw [hfun, hder]
    exact hmul


-- Section 3: Polynomial root branches on regular arcs of the unit circle

private def unitCirc (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

private def unitCirc' (t : ℝ) : ℂ :=
  Complex.I * Complex.exp ((t : ℂ) * Complex.I)

private lemma unitCirc_norm (t : ℝ) : ‖unitCirc t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private lemma unitCirc_continuous : Continuous unitCirc :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma unitCirc'_continuous : Continuous unitCirc' :=
  continuous_const.mul unitCirc_continuous

private lemma unitCirc_hasStrictDerivAt (t : ℝ) :
    HasStrictDerivAt unitCirc (unitCirc' t) t := by
  have h1 : HasStrictDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasStrictDerivAt (x := t)).mul_const Complex.I
  have h2 := (Complex.hasStrictDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
  rw [mul_comm (Complex.exp _) Complex.I] at h2
  exact h2

private lemma unitCirc_norm_sub_le (s t : ℝ) : ‖unitCirc s - unitCirc t‖ ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ => (unitCirc_hasStrictDerivAt x).hasDerivAt.differentiableAt)
    (fun x _ => by
      rw [(unitCirc_hasStrictDerivAt x).hasDerivAt.deriv]
      simp [unitCirc', Complex.norm_exp_ofReal_mul_I])
    (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using h

private lemma unitCirc_injOn_Ioo : InjOn unitCirc (Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro s hs t ht heq
  rw [unitCirc, unitCirc, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hk' : ((s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hk
  have hzero : (s : ℂ) - (t : ℂ) - (k : ℂ) * (2 * Real.pi) = 0 :=
    (mul_eq_zero.mp hk').resolve_right Complex.I_ne_zero
  have hreal : s - t - (k : ℝ) * (2 * Real.pi) = 0 := by
    have := congr_arg Complex.re hzero
    simpa using this
  have hlt1 : -(2 * Real.pi) < s - t := by linarith [hs.1, ht.2]
  have hlt2 : s - t < 2 * Real.pi := by linarith [hs.2, ht.1]
  have hk_lt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt2 : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_lt1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt2
    omega
  subst hk0
  simp at hreal
  linarith

private lemma exists_unitCirc_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), unitCirc t = w := by
  have hexp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h
  by_cases harg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi w) (by linarith [Real.pi_pos])⟩, hexp⟩
  · push Not at harg
    refine ⟨w.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
    rw [unitCirc, Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact hexp

private lemma local_branches_at_reg_circ {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b r₀ : ℝ} (hr₀ : r₀ ∈ Ioo a b)
    (hreg : ∀ z : ℂ, Q.eval z = unitCirc r₀ → Q.derivative.eval z ≠ 0) :
    ∃ (δ : ℝ) (ψ : Fin n → ℝ → ℂ), 0 < δ ∧ Ioo (r₀ - δ) (r₀ + δ) ⊆ Ioo a b ∧
      (∀ j, ContinuousOn (ψ j) (Ioo (r₀ - δ) (r₀ + δ))) ∧
      (∀ j, ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Q.eval (ψ j r) = unitCirc r) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), Function.Injective (fun j => ψ j r)) ∧
      (∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, ψ j r = z) := by
  obtain ⟨z, hinj, heval, hsurj, -⟩ := poly_regular_roots_equiv hn hQd hreg
  let hf : ∀ j : Fin n, HasStrictFDerivAt (fun w => Q.eval w)
      (complexMulEquiv (Q.derivative.eval (z j)) (hreg (z j) (heval j)) : ℂ →L[ℝ] ℂ) (z j) :=
    fun j => hasStrictFDerivAt_of_complex_hasStrictDerivAt
      (poly_hasStrictDerivAt Q (z j)) (hreg (z j) (heval j))
  let e : Fin n → OpenPartialHomeomorph ℂ ℂ := fun j =>
    (hf j).toOpenPartialHomeomorph (fun w => Q.eval w)
  have he_src : ∀ j, z j ∈ (e j).source := fun j =>
    (hf j).mem_toOpenPartialHomeomorph_source
  have he_coe : ∀ j w, e j w = Q.eval w := fun j w =>
    congr_fun (hf j).toOpenPartialHomeomorph_coe w
  have he_symm_apply : ∀ j w, w ∈ (e j).target → Q.eval ((e j).symm w) = w := fun j w hw => by
    rw [← he_coe j ((e j).symm w)]
    exact (e j).right_inv hw
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧
      (∀ j, Metric.ball (z j) ε ⊆ (e j).source) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (z i) ε) (Metric.ball (z j) ε)) := by
    have hε1 : ∀ j, ∃ ε > 0, Metric.ball (z j) ε ⊆ (e j).source := fun j =>
      Metric.isOpen_iff.mp (e j).open_source (z j) (he_src j)
    choose ε1 hε1_pos hε1_sub using hε1
    have hpair : ∀ i j : Fin n, ∃ d > 0, i ≠ j → d ≤ dist (z i) (z j) / 2 := by
      intro i j
      by_cases h : i = j
      · exact ⟨1, zero_lt_one, fun hne => absurd h hne⟩
      · refine ⟨dist (z i) (z j) / 2, by positivity [dist_pos.mpr (hinj.ne h)], fun _ => le_rfl⟩
    choose d hd_pos hd_le using hpair
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact Finset.univ_nonempty
    let ε_src := (Finset.univ.image ε1).min' (hne_fin.image _)
    let ε_sep := ((Finset.univ ×ˢ Finset.univ).image (fun p : Fin n × Fin n => d p.1 p.2)).min'
      ((hne_fin.product hne_fin).image _)
    have hε_src_pos : 0 < ε_src := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact hε1_pos j
    have hε_sep_pos : 0 < ε_sep := by
      rw [Finset.lt_min'_iff]
      rintro y hy
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hd_pos p.1 p.2
    refine ⟨min ε_src ε_sep, lt_min hε_src_pos hε_sep_pos, ?_, ?_⟩
    · intro j
      refine (Metric.ball_subset_ball ?_).trans (hε1_sub j)
      exact (min_le_left _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hwi hwj
      have h1 : min ε_src ε_sep ≤ dist (z i) (z j) / 2 :=
        ((min_le_right _ _).trans (Finset.min'_le _ _
          (Finset.mem_image_of_mem (fun p : Fin n × Fin n => d p.1 p.2)
            (Finset.mem_univ (i, j))))).trans (hd_le i j hij)
      have htri := dist_triangle (z i) w (z j)
      rw [dist_comm w (z j)] at htri
      simp only [Metric.mem_ball, dist_comm w] at hwi hwj
      linarith
  obtain ⟨ε, hε_pos, hε_sub, hε_disj⟩ := hε_exists
  let Uj : Fin n → Set ℂ := fun j => (e j).target ∩ (e j).symm ⁻¹' Metric.ball (z j) ε
  have hUj_open : ∀ j, IsOpen (Uj j) := fun j =>
    (e j).continuousOn_symm.isOpen_inter_preimage (e j).open_target Metric.isOpen_ball
  have hUj_mem : ∀ j, unitCirc r₀ ∈ Uj j := fun j => by
    have ht : unitCirc r₀ ∈ (e j).target := by
      rw [← heval j, ← he_coe j]
      exact (e j).map_source (he_src j)
    refine ⟨ht, ?_⟩
    show (e j).symm (unitCirc r₀) ∈ Metric.ball (z j) ε
    rw [← heval j, ← he_coe j, (e j).left_inv (he_src j)]
    exact Metric.mem_ball_self hε_pos
  have hU_open : IsOpen (⋂ j : Fin n, Uj j) := isOpen_iInter_of_finite hUj_open
  have hU_mem : unitCirc r₀ ∈ ⋂ j : Fin n, Uj j := Set.mem_iInter.mpr hUj_mem
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open (unitCirc r₀) hU_mem
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hQm (by omega) 1 (by norm_num)
  let K : Set ℂ := Metric.closedBall 0 R \ ⋃ j : Fin n, Metric.ball (z j) ε
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hδ₂_exists : ∃ δ₂ > 0, ∀ w ∈ K, δ₂ ≤ ‖Q.eval w - unitCirc r₀‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀min⟩ := hK_comp.exists_isMinOn hKne
        ((Q.continuous.sub continuous_const).norm.continuousOn)
      have hw₀_pos : 0 < ‖Q.eval w₀ - unitCirc r₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        obtain ⟨j, hj⟩ := hsurj w₀ heq
        exact hw₀K.2 (Set.mem_iUnion.mpr ⟨j, by rw [← hj]; exact Metric.mem_ball_self hε_pos⟩)
      exact ⟨‖Q.eval w₀ - unitCirc r₀‖, hw₀_pos, fun w hw => hw₀min hw⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hKne] at hw; exact hw.elim⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂_exists
  let δ := min (min (min (r₀ - a) (b - r₀)) δ₁) δ₂
  have hδ_pos : 0 < δ := by
    have ha : 0 < r₀ - a := sub_pos.mpr hr₀.1
    have hb : 0 < b - r₀ := sub_pos.mpr hr₀.2
    positivity
  let ψ : Fin n → ℝ → ℂ := fun j r => (e j).symm (unitCirc r)
  have hmemU : ∀ r ∈ Ioo (r₀ - δ) (r₀ + δ), unitCirc r ∈ ⋂ j : Fin n, Uj j := by
    intro r hr
    apply hδ₁_sub
    rw [Metric.mem_ball, Complex.dist_eq]
    have h0 := unitCirc_norm_sub_le r r₀
    have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨δ, ψ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have h1 : δ ≤ r₀ - a := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    have h2 : δ ≤ b - r₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · intro j
    have hmap : MapsTo unitCirc (Ioo (r₀ - δ) (r₀ + δ)) (e j).target :=
      fun r hr => (Set.mem_iInter.mp (hmemU r hr) j).1
    exact (e j).continuousOn_symm.comp unitCirc_continuous.continuousOn hmap
  · intro j r hr
    exact he_symm_apply j (unitCirc r) (Set.mem_iInter.mp (hmemU r hr) j).1
  · intro r hr i j hij
    by_contra hne
    have hi : ψ i r ∈ Metric.ball (z i) ε := (Set.mem_iInter.mp (hmemU r hr) i).2
    have hj : ψ j r ∈ Metric.ball (z j) ε := (Set.mem_iInter.mp (hmemU r hr) j).2
    dsimp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.mp (hε_disj i j hne) hi hj
  · intro r hr w hw
    have hdist : ‖Q.eval w - unitCirc r₀‖ < δ₂ := by
      rw [hw]
      have h0 := unitCirc_norm_sub_le r r₀
      have h1 : |r - r₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : δ ≤ δ₂ := min_le_right _ _
      linarith
    have hwR : w ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bound w (by rw [hw, unitCirc_norm])
    have hw_union : w ∈ ⋃ j : Fin n, Metric.ball (z j) ε := by
      by_contra hnot
      have := hδ₂_le w ⟨hwR, hnot⟩
      linarith
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw_union
    refine ⟨j, ?_⟩
    have hw_src : w ∈ (e j).source := hε_sub j hj
    dsimp [ψ]
    rw [← hw, ← he_coe j w, (e j).left_inv hw_src]

private lemma clopen_subset_eq_univ_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {A : Set S} (hA : IsClopen A) (hne : A.Nonempty) :
    A = Set.univ := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  exact hA.eq_univ hne

private lemma unique_lift_on_uIcc_circ {Q : ℂ[X]} {a b r₀ c : ℝ}
    (hr₀ : r₀ ∈ Ioo a b) (hc : c ∈ Ioo a b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0)
    {u v : ℝ → ℂ} (hu : ContinuousOn u (uIcc r₀ c)) (hv : ContinuousOn v (uIcc r₀ c))
    (hQu : ∀ r ∈ uIcc r₀ c, Q.eval (u r) = unitCirc r)
    (hQv : ∀ r ∈ uIcc r₀ c, Q.eval (v r) = unitCirc r)
    (heq₀ : u r₀ = v r₀) :
    ∀ r ∈ uIcc r₀ c, u r = v r := by
  let S : Set ℝ := uIcc r₀ c
  have hS_sub : S ⊆ Ioo a b := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
    · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
  have hA_closed : IsClosed {r : S | u r.1 = v r.1} := by
    have hcu : Continuous (fun r : S => u r.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun r : S => v r.1) := continuousOn_iff_continuous_domRestrict.mp hv
    exact isClosed_eq hcu hcv
  have hA_open : IsOpen {r : S | u r.1 = v r.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨r, hrS⟩ heq
    have hne : Q.derivative.eval (u r) ≠ 0 := hreg r (hS_sub hrS) (u r) (hQu r hrS)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (u r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : u r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hcu : Continuous (fun t : S => u t.1) := continuousOn_iff_continuous_domRestrict.mp hu
    have hcv : Continuous (fun t : S => v t.1) := continuousOn_iff_continuous_domRestrict.mp hv
    have hnbhd : {t : S | u t.1 ∈ e.source ∧ v t.1 ∈ e.source} ∈ 𝓝 (⟨r, hrS⟩ : S) := by
      refine Filter.inter_mem ?_ ?_
      · exact hcu.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
      · exact hcv.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [← heq]; exact hsrc))
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨t, htS⟩ ⟨htu, htv⟩
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    exact e.injOn htu htv (by rw [hcoe, hcoe, hQu t htS, hQv t htS])
  have huniv : {r : S | u r.1 = v r.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_uIcc ⟨hA_closed, hA_open⟩
      ⟨⟨r₀, left_mem_uIcc⟩, heq₀⟩
  intro r hr
  have : (⟨r, hr⟩ : S) ∈ ({t : S | u t.1 = v t.1} : Set S) := by rw [huniv]; trivial
  exact this

private lemma exists_branches_on_Ioo_circ {n : ℕ} (hn : 2 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {a b : ℝ} (hab : a < b)
    (hreg : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → Q.derivative.eval z ≠ 0) :
    ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo a b, HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b)) ∧
      (∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z) := by
  set r₀ : ℝ := (a + b) / 2 with hr₀_def
  have hr₀ : r₀ ∈ Ioo a b := ⟨by linarith [hr₀_def], by linarith [hr₀_def]⟩
  obtain ⟨z₀, hz₀_inj, hz₀_eval, -, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r₀ hr₀)
  let Good : ℝ → Prop := fun c =>
    ∃ γ : Fin n → ℝ → ℂ, (∀ j, γ j r₀ = z₀ j) ∧
      (∀ j, ContinuousOn (γ j) (uIcc r₀ c)) ∧
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γ j r) = unitCirc r)
  have hGood_r₀ : Good r₀ :=
    ⟨fun j _ => z₀ j, fun _ => rfl, fun _ => continuousOn_const, fun j r hr => by
      rw [uIcc_self, Set.mem_singleton_iff] at hr; rw [hr]; exact hz₀_eval j⟩
  have hstep : ∀ c ∈ Ioo a b, ∀ c' ∈ Ioo a b, Good c →
      (∃ ψ : Fin n → ℝ → ℂ,
        (∀ j, ContinuousOn (ψ j) (uIcc c c')) ∧
        (∀ j, ∀ r ∈ uIcc c c', Q.eval (ψ j r) = unitCirc r) ∧
        (∀ z : ℂ, Q.eval z = unitCirc c → ∃ k, ψ k c = z)) →
      Good c' := by
    intro c hc c' hc' ⟨γ, hγ0, hγc, hγQ⟩ ⟨ψ, hψc, hψQ, hψsurj⟩
    have hmatch : ∀ j : Fin n, ∃ k : Fin n, ψ k c = γ j c := fun j =>
      hψsurj (γ j c) (hγQ j c right_mem_uIcc)
    choose perm hperm using hmatch
    classical
    let γ' : Fin n → ℝ → ℂ := fun j r => if r ∈ uIcc r₀ c then γ j r else ψ (perm j) r
    have hsub : uIcc r₀ c' ⊆ uIcc r₀ c ∪ uIcc c c' := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      by_cases hrc : r ∈ uIcc r₀ c
      · exact Or.inl hrc
      · refine Or.inr ?_
        rw [Set.mem_uIcc] at hrc ⊢
        push Not at hrc
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hrc.1 h1).le, h2⟩
        · have hrc_lt : r < c := by
            by_contra hge; push Not at hge
            exact not_lt.mpr h2 (hrc.2 hge)
          exact Or.inr ⟨h1, hrc_lt.le⟩
    refine ⟨γ', ?_, ?_, ?_⟩
    · intro j
      simp [γ', left_mem_uIcc, hγ0 j]
    · intro j
      have hc1 : ContinuousOn (γ' j) (uIcc r₀ c) :=
        (hγc j).congr fun r hr => by simp [γ', hr]
      have hc2 : ContinuousOn (γ' j) (uIcc c c') := by
        refine (hψc (perm j)).congr fun r hr => ?_
        by_cases hrc : r ∈ uIcc r₀ c
        · simp only [γ', hrc, ↓reduceIte]
          have hsub_both : uIcc c r ⊆ uIcc r₀ c ∧ uIcc c r ⊆ uIcc c c' := by
            constructor
            · intro t ht
              rw [Set.mem_uIcc] at ht hrc ⊢
              rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
            · intro t ht
              rw [Set.mem_uIcc] at ht hr ⊢
              rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
                · exact Or.inl ⟨by linarith, by linarith⟩
              · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
                · exact Or.inr ⟨by linarith, by linarith⟩
          have hr_mem : r ∈ Ioo a b := by
            rw [Set.mem_uIcc] at hrc
            rcases hrc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
            · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
          exact (unique_lift_on_uIcc_circ hc hr_mem hreg
            ((hγc j).mono hsub_both.1) ((hψc (perm j)).mono hsub_both.2)
            (fun t ht => hγQ j t (hsub_both.1 ht))
            (fun t ht => hψQ (perm j) t (hsub_both.2 ht))
            (hperm j).symm) r right_mem_uIcc
        · simp [γ', hrc]
      exact (hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc).mono hsub
    · intro j r hr
      by_cases hrc : r ∈ uIcc r₀ c
      · simp only [γ', hrc, ↓reduceIte]; exact hγQ j r hrc
      · simp only [γ', hrc, ↓reduceIte]
        have hr2 : r ∈ uIcc c c' := (hsub hr).resolve_left hrc
        exact hψQ (perm j) r hr2
  have hGood_open : IsOpen {x : Ioo a b | Good x.1} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc'
    have hsub_u : uIcc c c' ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c hc c' hc' hGc ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c ⟨by linarith, by linarith⟩⟩
  have hGood_closed : IsClosed {x : Ioo a b | Good x.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨c, hc⟩ hnotGc
    obtain ⟨δ, ψ, hδ_pos, hδ_sub, hψc, hψQ, -, hψsurj⟩ :=
      local_branches_at_reg_circ (by omega) hQm hQd hc (hreg c hc)
    have hnbhd : {x : Ioo a b | x.1 ∈ Ioo (c - δ) (c + δ)} ∈ 𝓝 (⟨c, hc⟩ : Ioo a b) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    refine Filter.mem_of_superset hnbhd ?_
    rintro ⟨c', hc'⟩ hcc' hGc'
    apply hnotGc
    have hsub_u : uIcc c' c ⊆ Ioo (c - δ) (c + δ) := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
      · exact ⟨by linarith [hcc'.1], by linarith [hcc'.2]⟩
    exact hstep c' hc' c hc hGc' ⟨ψ, fun j => (hψc j).mono hsub_u,
      fun j r hr => hψQ j r (hsub_u hr), hψsurj c' hcc'⟩
  have hGood_univ : {x : Ioo a b | Good x.1} = Set.univ :=
    clopen_subset_eq_univ_of_isPreconnected isPreconnected_Ioo ⟨hGood_closed, hGood_open⟩
      ⟨⟨r₀, hr₀⟩, hGood_r₀⟩
  have hGood_all : ∀ c ∈ Ioo a b, Good c := fun c hc => by
    have : (⟨c, hc⟩ : Ioo a b) ∈ ({x : Ioo a b | Good x.1} : Set (Ioo a b)) := by
      rw [hGood_univ]; trivial
    exact this
  classical
  let γ : Fin n → ℝ → ℂ := fun j r =>
    if hr : r ∈ Ioo a b then (Classical.choose (hGood_all r hr)) j r else 0
  have hγ_eq_choose : ∀ c (hc : c ∈ Ioo a b),
      ∀ (γc : Fin n → ℝ → ℂ), (∀ j, γc j r₀ = z₀ j) →
      (∀ j, ContinuousOn (γc j) (uIcc r₀ c)) →
      (∀ j, ∀ r ∈ uIcc r₀ c, Q.eval (γc j r) = unitCirc r) →
      ∀ j, ∀ r ∈ uIcc r₀ c, γ j r = γc j r := by
    intro c hc γc h0 hcc hcQ j r hr
    have hr_mem : r ∈ Ioo a b := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hr₀.1 h1, lt_of_le_of_lt h2 hc.2⟩
      · exact ⟨lt_of_lt_of_le hc.1 h1, lt_of_le_of_lt h2 hr₀.2⟩
    simp only [γ, hr_mem, ↓reduceDIte]
    have hspec := Classical.choose_spec (hGood_all r hr_mem)
    have hsub_r : uIcc r₀ r ⊆ uIcc r₀ c := by
      intro t ht
      rw [Set.mem_uIcc] at ht hr ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
      · rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    exact unique_lift_on_uIcc_circ hr₀ hr_mem hreg
      (hspec.2.1 j) ((hcc j).mono hsub_r)
      (hspec.2.2 j) (fun t ht => hcQ j t (hsub_r ht))
      (by rw [hspec.1 j, h0 j]) r right_mem_uIcc
  have hγQ : ∀ j, ∀ r ∈ Ioo a b, Q.eval (γ j r) = unitCirc r := by
    intro j r hr
    simp only [γ, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hGood_all r hr)).2.2 j r right_mem_uIcc
  have hγ_cont : ∀ j, ContinuousOn (γ j) (Ioo a b) := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨r, hr⟩
    obtain ⟨c, hc, hrc⟩ : ∃ c ∈ Ioo a b, r ∈ interior (uIcc r₀ c) ∨ r = r₀ := by
      by_cases h : r = r₀
      · exact ⟨r₀, hr₀, Or.inr h⟩
      · rcases lt_or_gt_of_ne h with hlt | hgt
        · refine ⟨(a + r) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_ge (by linarith [hr.1] : (a + r) / 2 ≤ r₀), interior_Icc]
          exact ⟨by linarith [hr.1], hlt⟩
        · refine ⟨(r + b) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, Or.inl ?_⟩
          rw [Set.uIcc_of_le (by linarith [hr.2] : r₀ ≤ (r + b) / 2), interior_Icc]
          exact ⟨hgt, by linarith [hr.2]⟩
    rcases hrc with hint | rfl
    · obtain ⟨γc, h0, hcc, hcQ⟩ := hGood_all c hc
      have heq_on : ∀ t ∈ uIcc r₀ c, γ j t = γc j t := hγ_eq_choose c hc γc h0 hcc hcQ j
      have hca : ContinuousAt (γ j) r := by
        have hca' : ContinuousAt (γc j) r := (hcc j).continuousAt (mem_interior_iff_mem_nhds.mp hint)
        refine hca'.congr ?_
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with t ht
        exact (heq_on t ht).symm
      exact hca.comp continuous_subtype_val.continuousAt
    · set cL := (a + r₀) / 2 with hcL_def
      set cR := (r₀ + b) / 2 with hcR_def
      have hcL : cL ∈ Ioo a b := ⟨by linarith [hr₀.1, hcL_def], by linarith [hr₀.2, hcL_def]⟩
      have hcR : cR ∈ Ioo a b := ⟨by linarith [hr₀.1, hcR_def], by linarith [hr₀.2, hcR_def]⟩
      obtain ⟨γL, h0L, hcL_cont, hQL⟩ := hGood_all cL hcL
      obtain ⟨γR, h0R, hcR_cont, hQR⟩ := hGood_all cR hcR
      have h1 : ContinuousOn (γ j) (Icc cL r₀) := by
        have : Icc cL r₀ = uIcc r₀ cL := (Set.uIcc_of_ge (by linarith [hr₀.1, hcL_def])).symm
        rw [this]
        exact (hcL_cont j).congr fun t ht => hγ_eq_choose cL hcL γL h0L hcL_cont hQL j t ht
      have h2 : ContinuousOn (γ j) (Icc r₀ cR) := by
        have : Icc r₀ cR = uIcc r₀ cR := (Set.uIcc_of_le (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact (hcR_cont j).congr fun t ht => hγ_eq_choose cR hcR γR h0R hcR_cont hQR j t ht
      have hU : ContinuousOn (γ j) (Icc cL cR) := by
        have : Icc cL cR = Icc cL r₀ ∪ Icc r₀ cR :=
          (Set.Icc_union_Icc_eq_Icc (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def])).symm
        rw [this]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hca : ContinuousAt (γ j) r₀ :=
        hU.continuousAt (Icc_mem_nhds (by linarith [hr₀.1, hcL_def]) (by linarith [hr₀.2, hcR_def]))
      exact ContinuousAt.comp (f := Subtype.val) (g := γ j) hca continuous_subtype_val.continuousAt
  have hγ_deriv : ∀ j, ∀ r ∈ Ioo a b,
      HasStrictDerivAt (γ j) (unitCirc' r / Q.derivative.eval (γ j r)) r := by
    intro j r hr
    have hne : Q.derivative.eval (γ j r) ≠ 0 := hreg r hr (γ j r) (hγQ j r hr)
    let hf := hasStrictFDerivAt_of_complex_hasStrictDerivAt (poly_hasStrictDerivAt Q (γ j r)) hne
    let e := hf.toOpenPartialHomeomorph (fun w => Q.eval w)
    have hsrc : γ j r ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hinv_f := hf.to_localInverse
    rw [hγQ j r hr] at hinv_f
    have hcomp_f := hinv_f.comp r (unitCirc_hasStrictDerivAt r).hasStrictFDerivAt
    have hlin : (((complexMulEquiv (Q.derivative.eval (γ j r)) hne).symm : ℂ →L[ℝ] ℂ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (unitCirc' r))) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (unitCirc' r / Q.derivative.eval (γ j r)) := by
      ext
      simp [complexMulEquiv, div_eq_inv_mul, mul_comm]
    have hcomp : HasStrictDerivAt (fun t : ℝ => e.symm (unitCirc t))
        (unitCirc' r / Q.derivative.eval (γ j r)) r := by
      rw [hlin] at hcomp_f
      exact hcomp_f
    have hca : ContinuousAt (γ j) r := (hγ_cont j).continuousAt (isOpen_Ioo.mem_nhds hr)
    have hcoe : ∀ w, e w = Q.eval w := fun w => congr_fun hf.toOpenPartialHomeomorph_coe w
    have hmem : ∀ᶠ t in 𝓝 r, γ j t = e.symm (unitCirc t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr,
        hca.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with t ht htsrc
      have hQt : Q.eval (γ j t) = unitCirc t := hγQ j t ht
      have hli := e.left_inv htsrc
      rw [hcoe, hQt] at hli
      exact hli.symm
    exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmem)
  have hγ'_cont : ∀ j, ContinuousOn (fun r => unitCirc' r / Q.derivative.eval (γ j r)) (Ioo a b) := by
    intro j
    exact unitCirc'_continuous.continuousOn.div
      (Q.derivative.continuous.comp_continuousOn (hγ_cont j))
      (fun r hr => hreg r hr (γ j r) (hγQ j r hr))
  have hγ_inj : ∀ r ∈ Ioo a b, Function.Injective (fun j => γ j r) := by
    intro r hr i j hij
    have hspec := Classical.choose_spec (hGood_all r hr)
    have hi_eq : ∀ t ∈ uIcc r₀ r, γ i t = (Classical.choose (hGood_all r hr)) i t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 i
    have hj_eq : ∀ t ∈ uIcc r₀ r, γ j t = (Classical.choose (hGood_all r hr)) j t :=
      hγ_eq_choose r hr _ hspec.1 hspec.2.1 hspec.2.2 j
    have heq_all := unique_lift_on_uIcc_circ hr hr₀ hreg
      ((hspec.2.1 i).mono (by rw [uIcc_comm])) ((hspec.2.1 j).mono (by rw [uIcc_comm]))
      (fun t ht => hspec.2.2 i t (by rwa [uIcc_comm] at ht))
      (fun t ht => hspec.2.2 j t (by rwa [uIcc_comm] at ht))
      (by rw [← hi_eq r right_mem_uIcc, ← hj_eq r right_mem_uIcc]; exact hij)
    have h0 := heq_all r₀ right_mem_uIcc
    rw [hspec.1 i, hspec.1 j] at h0
    exact hz₀_inj h0
  have hγ_surj : ∀ r ∈ Ioo a b, ∀ z : ℂ, Q.eval z = unitCirc r → ∃ j, γ j r = z := by
    intro r hr z hz
    obtain ⟨w, hwinj, hweval, hwsurj, -⟩ := poly_regular_roots_equiv (by omega) hQd (hreg r hr)
    have himg_sub : Finset.univ.image (fun j : Fin n => γ j r) ⊆
        Finset.univ.image (fun j : Fin n => w j) := by
      intro u hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨k, hk⟩ := hwsurj (γ j r) (hγQ j r hr)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin n => γ j r)).card =
        (Finset.univ.image (fun j : Fin n => w j)).card := by
      rw [Finset.card_image_of_injective _ (hγ_inj r hr),
        Finset.card_image_of_injective _ hwinj]
    have heq_set := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    obtain ⟨k, hk⟩ := hwsurj z hz
    have hz_mem : z ∈ Finset.univ.image (fun j : Fin n => γ j r) := by
      rw [heq_set]
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz_mem
    exact ⟨j, hj⟩
  exact ⟨γ, hγQ, hγ_deriv, hγ'_cont, hγ_inj, hγ_surj⟩

-- Section 4: Crofton identity for lemniscates of monic polynomials

private lemma lemniscate_line_roots_finite_and_card_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) (θ h : ℝ) :
    let S : Set ℝ := {x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
    S.Finite ∧ S.ncard ≤ 2 * n := by
  intro S
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  let L : ℂ[X] := C u * X + C (u * ((h : ℂ) * Complex.I))
  have hL_deg : L.natDegree = 1 := by
    have h1 : (C u * X : ℂ[X]).natDegree = 1 := Polynomial.natDegree_C_mul_X u hu_ne
    have hlt : (C (u * ((h : ℂ) * Complex.I)) : ℂ[X]).natDegree < (C u * X : ℂ[X]).natDegree := by
      rw [Polynomial.natDegree_C, h1]; exact zero_lt_one
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
  have hL_lc : L.leadingCoeff = u := by
    rw [Polynomial.leadingCoeff, hL_deg]
    simp [L]
  let q : ℂ[X] := P.comp L
  have hq_deg : q.natDegree = n := by
    rw [Polynomial.natDegree_comp, hPd, hL_deg, mul_one]
  have hq_lc : q.leadingCoeff = u ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero), hPm.leadingCoeff,
      one_mul, hL_lc, hPd]
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hq_lc
    exact pow_ne_zero n hu_ne hq_lc.symm
  let qbar : ℂ[X] := q.map (starRingEnd ℂ)
  have hqb_deg : qbar.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hq_deg]
  have hqb_lc : qbar.leadingCoeff = starRingEnd ℂ (u ^ n) := by
    rw [Polynomial.leadingCoeff_map_of_injective (starRingEnd ℂ).injective, hq_lc]
  have hqb_ne : qbar ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hqb_lc
    exact (map_ne_zero (starRingEnd ℂ)).mpr (pow_ne_zero n hu_ne) hqb_lc.symm
  have hprod_deg : (q * qbar).natDegree = 2 * n := by
    rw [Polynomial.natDegree_mul hq_ne hqb_ne, hq_deg, hqb_deg]; omega
  let R : ℂ[X] := q * qbar - 1
  have hR_deg : R.natDegree = 2 * n := by
    have hlt : (1 : ℂ[X]).natDegree < (q * qbar).natDegree := by
      rw [Polynomial.natDegree_one, hprod_deg]; omega
    dsimp only [R]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rwa [Polynomial.natDegree_neg]),
      hprod_deg]
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
  have hsub : (fun x : ℝ => (x : ℂ)) '' S ⊆ (R.roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    have hLx : L.eval (x : ℂ) = u * ((x : ℂ) + (h : ℂ) * Complex.I) := by
      simp [L, mul_add]
    have hqx : q.eval (x : ℂ) = P.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      rw [Polynomial.eval_comp, hLx]
    have hqbx : qbar.eval (x : ℂ) = starRingEnd ℂ (q.eval (x : ℂ)) := by
      dsimp only [qbar]
      rw [Polynomial.eval_map]
      have h1 : Polynomial.eval₂ (starRingEnd ℂ) (x : ℂ) q =
          (starRingEnd ℂ) (q.eval ((starRingEnd ℂ) (x : ℂ))) := by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, Polynomial.eval_add, map_add, hp₁, hp₂]
        | monomial k a =>
          simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow,
            RingHomCompTriple.comp_apply]
          congr 1
      rw [h1, Complex.conj_ofReal]
    have hnorm : ‖q.eval (x : ℂ)‖ = 1 := by rw [hqx]; exact hx
    have hns : Complex.normSq (q.eval (x : ℂ)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, hqbx]
    rw [Complex.mul_conj, hns, Complex.ofReal_one, sub_self]
  have hfin_img : ((fun x : ℝ => (x : ℂ)) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  have hfin : S.Finite := hfin_img.of_finite_image Complex.ofReal_injective.injOn
  refine ⟨hfin, ?_⟩
  calc S.ncard = ((fun x : ℝ => (x : ℂ)) '' S).ncard :=
        (Set.ncard_image_of_injective S Complex.ofReal_injective).symm
    _ ≤ (R.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = R.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ R.roots.card := Multiset.toFinset_card_le _
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ = 2 * n := hR_deg

private lemma lemniscate_line_empty_of_abs_gt {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    ∃ R > 0, ∀ θ h : ℝ, R < |h| →
      {x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
  obtain ⟨R, hR_pos, hR_bound⟩ := poly_norm_bound_of_eval_le hPm (by omega) 1 (by norm_num)
  refine ⟨R, hR_pos, fun θ h hh => ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hx
  have hle := hR_bound _ (le_of_eq hx)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at hle
  have him : |h| ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
    calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  linarith


private lemma limsup_lintegral_le_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ≥0∞} (g : α → ℝ≥0∞)
    (hf : ∀ k, AEMeasurable (f k) μ)
    (hle : ∀ k, f k ≤ᵐ[μ] g)
    (hg : ∫⁻ a, g a ∂μ ≠ ⊤) :
    Filter.limsup (fun k => ∫⁻ a, f k a ∂μ) atTop ≤
      ∫⁻ a, Filter.limsup (fun k => f k a) atTop ∂μ := by
  let fm : ℕ → α → ℝ≥0∞ := fun k => (hf k).mk (f k)
  have hfm_meas : ∀ k, Measurable (fm k) := fun k => (hf k).measurable_mk
  have hfm_ae : ∀ k, f k =ᵐ[μ] fm k := fun k => (hf k).ae_eq_mk
  have hfm_le : ∀ k, fm k ≤ᵐ[μ] g := fun k => by
    filter_upwards [hfm_ae k, hle k] with a ha hga
    rw [← ha]; exact hga
  have hint_eq : (fun k => ∫⁻ a, f k a ∂μ) = (fun k => ∫⁻ a, fm k a ∂μ) := by
    ext k; exact lintegral_congr_ae (hfm_ae k)
  have hlimsup_ae : (fun a => Filter.limsup (fun k => fm k a) atTop) =ᵐ[μ]
      (fun a => Filter.limsup (fun k => f k a) atTop) := by
    have hall : ∀ᵐ a ∂μ, ∀ k, f k a = fm k a := ae_all_iff.mpr hfm_ae
    filter_upwards [hall] with a ha
    congr 1; ext k; exact (ha k).symm
  rw [hint_eq, ← lintegral_congr_ae hlimsup_ae]
  exact MeasureTheory.limsup_lintegral_le g hfm_meas hfm_le hg


/- ### Exterior coeff k=1 Section 2: Algebraic identity, Cauchy derivative bound, and r > 1 weighted Bessel bound -/

private lemma divByMonic_q_sq {n : ℕ} (hn : 2 ≤ n) {q : ℂ[X]} (hqm : q.Monic)
    (hqd : q.natDegree = n) :
    (C ((n : ℂ)⁻¹) * q.derivative).Monic ∧
    (C ((n : ℂ)⁻¹) * q.derivative).natDegree = n - 1 ∧
    q ^ 2 = q.derivative * (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))) +
      (q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative)) ∧
    (q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative)).natDegree ≤ n - 2 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqd_coeff_top : q.derivative.coeff (n - 1) = (n : ℂ) := by
    rw [Polynomial.coeff_derivative]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, ← hqd, hqm.coeff_natDegree, one_mul, hqd, ← Nat.cast_add_one, h1]
  have hqd_deg : q.derivative.natDegree = n - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hqd_coeff_top]; exact hn0))
    calc q.derivative.natDegree ≤ q.natDegree - 1 := Polynomial.natDegree_derivative_le q
      _ = n - 1 := by rw [hqd]
  have hqd_lc : q.derivative.leadingCoeff = (n : ℂ) := by
    rw [Polynomial.leadingCoeff, hqd_deg, hqd_coeff_top]
  have hd_monic : (C ((n : ℂ)⁻¹) * q.derivative).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hqd_lc,
      inv_mul_cancel₀ hn0]
  have hd_deg : (C ((n : ℂ)⁻¹) * q.derivative).natDegree = n - 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hn0), hqd_deg]
  have hdiv : q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative) +
      (C ((n : ℂ)⁻¹) * q.derivative) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative)) = q ^ 2 :=
    Polynomial.modByMonic_add_div (q ^ 2) (C ((n : ℂ)⁻¹) * q.derivative)
  have hmul : q.derivative * (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))) =
      (C ((n : ℂ)⁻¹) * q.derivative) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative)) := by
    rw [← mul_assoc, mul_comm q.derivative]
  have hq2 : q ^ 2 = q.derivative * (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))) +
      (q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative)) := by
    rw [hmul, add_comm, hdiv]
  have hRq_deg : (q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative)).natDegree ≤ n - 2 := by
    by_cases h0 : q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative) = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have hlt : (q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative)).degree <
          (C ((n : ℂ)⁻¹) * q.derivative).degree :=
        Polynomial.degree_modByMonic_lt (q ^ 2) hd_monic
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hd_monic.ne_zero,
        hd_deg] at hlt
      have hlt' : (q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative)).natDegree < n - 1 :=
        WithBot.coe_lt_coe.mp hlt
      omega
  exact ⟨hd_monic, hd_deg, hq2, hRq_deg⟩

private lemma poly_eval_norm_le_const_mul_pow {P : ℂ[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ C * ‖z‖ ^ d := by
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z hz => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k * z ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * ‖z‖ ^ k := by
        simp_rw [norm_mul, norm_pow]
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * ‖z‖ ^ d := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkd : k ≤ d := by
          have := Finset.mem_range.mp hk
          omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hkd) (norm_nonneg _)
    _ = (∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖) * ‖z‖ ^ d := by
        rw [Finset.sum_mul]

private lemma norm_Phi_le_two_mul {n : ℕ} (hn2 : 2 ≤ n) {q : ℂ[X]} (hqm : q.Monic)
    (hqd : q.natDegree = n) {r₀ : ℝ} {Φ : ℂ → ℂ}
    (hΦ_Q : ∀ w : ℂ, r₀ < ‖w‖ → q.eval (Φ w) = w ^ n) :
    ∀ w : ℂ, max r₀ (R0 n q) < ‖w‖ → ‖Φ w‖ ≤ 2 * ‖w‖ := by
  intro w hw
  have hwr0 : r₀ < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
  have hwR0 : R0 n q < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
  have hR0_ge2 : 2 ≤ R0 n q := two_le_R0 hqm hqd
  have hw_pos : 0 < ‖w‖ := by linarith
  by_contra hgt
  push Not at hgt
  have hΦ_gt_R0 : R0 n q < ‖Φ w‖ := by linarith
  have hqnorm : ‖qNorm n q (Φ w) - 1‖ ≤ (R0 n q - 2) / (‖Φ w‖ - 1) :=
    (qNorm_sub_one_le (by omega) hqm hqd (by linarith)).trans
      (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith))
  have hhalf : (R0 n q - 2) / (‖Φ w‖ - 1) ≤ 1 / 2 := by
    have h1 : 0 < ‖Φ w‖ - 1 := by linarith
    have h2 : 2 * (R0 n q - 2) ≤ ‖Φ w‖ - 1 := by linarith
    rw [div_le_div_iff₀ h1 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hqnorm_ge : 1 / 2 ≤ ‖qNorm n q (Φ w)‖ := by
    have h1 : 1 - ‖qNorm n q (Φ w)‖ ≤ ‖qNorm n q (Φ w) - 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (qNorm n q (Φ w))
      rw [norm_one, norm_sub_rev] at this
      exact this
    linarith
  have hqnorm_eq : ‖qNorm n q (Φ w)‖ = ‖w‖ ^ n / ‖Φ w‖ ^ n := by
    unfold qNorm
    rw [hΦ_Q w hwr0, norm_div, norm_pow, norm_pow]
  rw [hqnorm_eq, le_div_iff₀ (pow_pos (by linarith) n)] at hqnorm_ge
  have hpow_gt : (2 * ‖w‖) ^ n < ‖Φ w‖ ^ n :=
    pow_lt_pow_left₀ hgt (by positivity) (by omega)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hmul : ‖w‖ ^ n ≤ (1 / 2 : ℝ) * (2 * ‖w‖) ^ n := by
    rw [mul_pow]
    have : 1 ≤ (1 / 2 : ℝ) * 2 ^ n := by linarith
    nlinarith [pow_nonneg hw_pos.le n]
  linarith

private lemma circleIntegral_deriv_eq_zero {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr₀_lt_r : r₀ < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {w : ℂ | r₀ < ‖w‖}) :
    circleIntegral (deriv f) 0 r = 0 := by
  have hr_pos : 0 < r := lt_trans hr₀ hr₀_lt_r
  have hU_open : IsOpen {w : ℂ | r₀ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ {w : ℂ | r₀ < ‖w‖} := fun θ => by
    show r₀ < ‖circleMap 0 r θ‖
    rw [circleMap, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr₀_lt_r
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => f (circleMap 0 r t))
        (deriv (circleMap 0 r) θ • deriv f (circleMap 0 r θ)) θ := by
    intro θ _
    have hf_at : HasDerivAt f (deriv f (circleMap 0 r θ)) (circleMap 0 r θ) :=
      (hf.differentiableAt (hU_open.mem_nhds (hmem θ))).hasDerivAt
    have hcm : HasDerivAt (circleMap 0 r) (circleMap 0 r θ * Complex.I) θ :=
      hasDerivAt_circleMap 0 r θ
    have hcomp := hf_at.scomp θ hcm
    simpa [Function.comp_def, deriv_circleMap, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hcomp
  have hcont : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ • deriv f (circleMap 0 r θ)) := by
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap 0 r) θ) := by
      simp_rw [deriv_circleMap]; fun_prop
    have h2 : Continuous (fun θ : ℝ => deriv f (circleMap 0 r θ)) :=
      (hf.deriv hU_open).continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
    exact h1.smul h2
  unfold circleIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
    simp [circleMap, Complex.exp_two_pi_mul_I]
  rw [hper, sub_self]

private lemma circleIntegral_err_eq_zero {r₀ r : ℝ} (hr₀ : 1 < r₀) (hr₀_lt_r : r₀ < r)
    {E : ℂ → ℂ} (hE_diff : DifferentiableOn ℂ E {w : ℂ | r₀ < ‖w‖})
    {C R_bd : ℝ} (hE_bd : ∀ w : ℂ, R_bd ≤ ‖w‖ → ‖E w‖ ≤ C / ‖w‖ ^ 2)
    (k : ℕ) :
    circleIntegral (fun w => (w ^ k)⁻¹ * E w) 0 r = 0 := by
  let U : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hdiff : DifferentiableOn ℂ (fun w => (w ^ k)⁻¹ * E w) U := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (by linarith) hw)
    exact (((differentiableAt_id.pow k).inv (pow_ne_zero k hw_ne)).mul
      (hE_diff.differentiableAt (hU_open.mem_nhds hw))).differentiableWithinAt
  have hnorm_zero : ‖circleIntegral (fun w => (w ^ k)⁻¹ * E w) 0 r‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let R : ℝ := max (max (r + 1) (max R_bd 1)) (2 * Real.pi * C / ε + 1)
    have hR_gt_r : r < R := by
      have : r + 1 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hR_gt_r0 : r₀ < R := lt_trans hr₀_lt_r hR_gt_r
    have hR_ge_Rbd : R_bd ≤ R :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hR_ge_1 : 1 ≤ R :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hR_pos : 0 < R := by linarith
    have heq : circleIntegral (fun w => (w ^ k)⁻¹ * E w) 0 r =
        circleIntegral (fun w => (w ^ k)⁻¹ * E w) 0 R :=
      circleIntegral_eq_of_differentiableOn hr₀_lt_r hR_gt_r0 (by linarith) hdiff
    rw [heq]
    have hbound := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := R)
      (C := C / R ^ 2) (f := fun w => (w ^ k)⁻¹ * E w) hR_pos.le (fun w hw => ?_)
    · have h1 : 2 * Real.pi * R * (C / R ^ 2) = 2 * Real.pi * C / R := by
        field_simp [hR_pos.ne']
      rw [h1] at hbound
      have hR_gt_big : 2 * Real.pi * C / ε < R := by
        have : 2 * Real.pi * C / ε + 1 ≤ R := le_max_right _ _
        linarith
      have h2 : 2 * Real.pi * C / R ≤ ε := by
        rw [div_le_iff₀ hR_pos]
        have h3 := (div_lt_iff₀ hε).mp hR_gt_big
        linarith
      exact le_trans hbound h2
    · rw [Metric.mem_sphere, dist_zero_right] at hw
      have hR_eq : ‖w‖ = R := hw
      have hEw : ‖E w‖ ≤ C / R ^ 2 := by rw [← hR_eq]; exact hE_bd w (by linarith)
      have hwk : ‖(w ^ k)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_pow, hR_eq]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hR_ge_1)
      rw [norm_mul]
      calc ‖(w ^ k)⁻¹‖ * ‖E w‖ ≤ 1 * (C / R ^ 2) :=
            mul_le_mul hwk hEw (norm_nonneg _) zero_le_one
        _ = C / R ^ 2 := one_mul _
  exact norm_eq_zero.mp hnorm_zero

private lemma weighted_bessel_gt_one {n : ℕ} (hn2 : 2 ≤ n) {q : ℂ[X]} (hqm : q.Monic)
    (hqd : q.natDegree = n) (hcrit : ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1)
    {r : ℝ} (hr : 1 < r) :
    let x : ℝ := 1 / (n : ℝ)
    let a : ℝ := (1 + x) / 2
    let b : ℝ := (1 - x) / 2
    let Qq : ℂ[X] := C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))
    let FQ : ℂ → ℂ := fun z => z ^ (n - 1) *
      (qNorm n q z) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (qDerivNorm n q z) ^ (1 / 2 : ℂ)
    ∃ (r₀ : ℝ) (Φ : ℂ → ℂ),
      1 < r₀ ∧ r₀ < r ∧
      DifferentiableOn ℂ Φ {w : ℂ | r₀ < ‖w‖} ∧
      (∀ w : ℂ, r₀ < ‖w‖ → q.eval (Φ w) = w ^ n) ∧
      InjOn Φ {w : ℂ | r₀ < ‖w‖} ∧
      2 * Real.pi * r * (a ^ 2 * r ^ (2 * n) +
        b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 / 2 : ℂ) * Qq.derivative.eval (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ^ 2 *
        ‖deriv (fun t : ℝ => Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) θ‖ := by
  intro x a b Qq FQ
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0R : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pos : 0 < r := by linarith
  let r₀ : ℝ := (1 + r) / 2
  have hr₀ : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt_r : r₀ < r := by dsimp [r₀]; linarith
  obtain ⟨Φ, R_big, _, hRbig_r0, hΦ_diff, hΦ_Q, hΦ_inj, hΦ_left, hΦ_d_half, hΦ_d_tend⟩ :=
    exists_exterior_conformal_map hn2 hqm hqd hcrit hr₀
  obtain ⟨g, hg_diff, hg_sq, hg_log, hg_tend⟩ :=
    exists_sqrt_deriv hn2 hr₀ hRbig_r0 hΦ_diff hΦ_Q hΦ_d_half hΦ_d_tend
  let U : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  obtain ⟨hd_monic, hd_deg, hq2_eq, hRq_deg⟩ := divByMonic_q_sq hn2 hqm hqd
  let Rq : ℂ[X] := q ^ 2 %ₘ (C ((n : ℂ)⁻¹) * q.derivative)
  let F : ℂ → ℂ := fun w => ((1 / 2 : ℂ) * Qq.derivative.eval (Φ w)) * g w
  let H : ℂ → ℂ := fun w => Rq.eval (Φ w) * deriv Φ w / ((n : ℂ) * w ^ (n - 1))
  let E : ℂ → ℂ := fun w => deriv H w / (2 * g w)
  have hΦ_deriv_ne : ∀ w ∈ U, deriv Φ w ≠ 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (by linarith) hw)
    have hcomp_deriv : HasDerivAt (fun u => q.eval (Φ u))
        (q.derivative.eval (Φ w) * deriv Φ w) w :=
      (q.hasDerivAt (Φ w)).comp w (hΦ_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hpow_deriv : HasDerivAt (fun u : ℂ => u ^ n) ((n : ℂ) * w ^ (n - 1)) w :=
      hasDerivAt_pow n w
    have heq_ev : (fun u => q.eval (Φ u)) =ᶠ[𝓝 w] (fun u => u ^ n) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hw) fun u hu => hΦ_Q u hu
    have hderiv_eq : q.derivative.eval (Φ w) * deriv Φ w = (n : ℂ) * w ^ (n - 1) :=
      (hcomp_deriv.congr_of_eventuallyEq heq_ev.symm).unique hpow_deriv
    intro h0
    rw [h0, mul_zero] at hderiv_eq
    exact mul_ne_zero hn0 (pow_ne_zero (n - 1) hw_ne) hderiv_eq.symm
  have hg_ne : ∀ w ∈ U, g w ≠ 0 := fun w hw hg0 => by
    have := hg_sq w hw
    rw [hg0, zero_pow (by norm_num : 2 ≠ 0)] at this
    exact hΦ_deriv_ne w hw this.symm
  have hH_diff : DifferentiableOn ℂ H U := by
    intro w hw
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (by linarith) hw)
    have h1 : DifferentiableAt ℂ (fun u => Rq.eval (Φ u)) w :=
      (Rq.differentiableAt).comp w (hΦ_diff.differentiableAt (hU_open.mem_nhds hw))
    have h2 : DifferentiableAt ℂ (deriv Φ) w :=
      (hΦ_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds hw)
    have h3 : DifferentiableAt ℂ (fun u : ℂ => (n : ℂ) * u ^ (n - 1)) w :=
      (differentiableAt_const _).mul (differentiableAt_id.pow _)
    exact ((h1.mul h2).div h3 (mul_ne_zero hn0 (pow_ne_zero _ hw_ne))).differentiableWithinAt
  have hE_diff : DifferentiableOn ℂ E U := by
    intro w hw
    have h1 : DifferentiableAt ℂ (deriv H) w :=
      (hH_diff.deriv hU_open).differentiableAt (hU_open.mem_nhds hw)
    have h2 : DifferentiableAt ℂ (fun u => 2 * g u) w :=
      (differentiableAt_const _).mul (hg_diff.differentiableAt (hU_open.mem_nhds hw))
    exact (h1.div h2 (mul_ne_zero two_ne_zero (hg_ne w hw))).differentiableWithinAt
  have hF_eq : ∀ w ∈ U,
      F w = ((a : ℂ) * w ^ n * g w + (x : ℂ) * w ^ (n + 1) * deriv g w) - E w := by
    intro w hw
    have hQq_eq : ∀ u ∈ U,
        Qq.eval (Φ u) = (n : ℂ)⁻¹ * u ^ (n + 1) * (g u) ^ 2 - H u := by
      intro u hu
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (lt_trans (by linarith) hu)
      have hcomp_d : HasDerivAt (fun v => q.eval (Φ v))
          (q.derivative.eval (Φ u) * deriv Φ u) u :=
        (q.hasDerivAt (Φ u)).comp u (hΦ_diff.differentiableAt (hU_open.mem_nhds hu)).hasDerivAt
      have hev : (fun v => q.eval (Φ v)) =ᶠ[𝓝 u] (fun v => v ^ n) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hu) fun v hv => hΦ_Q v hv
      have hq'Φ' : q.derivative.eval (Φ u) * deriv Φ u = (n : ℂ) * u ^ (n - 1) :=
        (hcomp_d.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_pow n u)
      have hpeval := congrArg (Polynomial.eval (Φ u)) hq2_eq
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul] at hpeval
      rw [hΦ_Q u hu] at hpeval
      have hpeval' : (u ^ n) ^ 2 = q.derivative.eval (Φ u) * Qq.eval (Φ u) + Rq.eval (Φ u) := by
        simpa [Qq, Rq, Polynomial.eval_mul] using hpeval
      have hmul := congrArg (· * deriv Φ u) hpeval'
      rw [add_mul, show q.derivative.eval (Φ u) * Qq.eval (Φ u) * deriv Φ u =
          (q.derivative.eval (Φ u) * deriv Φ u) * Qq.eval (Φ u) by ring, hq'Φ'] at hmul
      have hden_ne : (n : ℂ) * u ^ (n - 1) ≠ 0 := mul_ne_zero hn0 (pow_ne_zero _ hu_ne)
      have hpow_id : (u ^ n) ^ 2 / ((n : ℂ) * u ^ (n - 1)) = (n : ℂ)⁻¹ * u ^ (n + 1) := by
        have h1 : (u ^ n) ^ 2 = u ^ (n - 1) * u ^ (n + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [h1]
        field_simp [hn0, pow_ne_zero (n - 1) hu_ne]
      have hsolve : Qq.eval (Φ u) =
          ((u ^ n) ^ 2 * deriv Φ u - Rq.eval (Φ u) * deriv Φ u) / ((n : ℂ) * u ^ (n - 1)) := by
        rw [eq_div_iff hden_ne]
        linear_combination -hmul
      rw [hsolve, sub_div, ← div_mul_eq_mul_div, hpow_id, hg_sq u hu]
    have hL_deriv : HasDerivAt (fun u => Qq.eval (Φ u))
        (Qq.derivative.eval (Φ w) * deriv Φ w) w :=
      (Qq.hasDerivAt (Φ w)).comp w (hΦ_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hg_at : HasDerivAt g (deriv g w) w :=
      (hg_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hH_at : HasDerivAt H (deriv H w) w :=
      (hH_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
    have hR1_at : HasDerivAt (fun u : ℂ => (n : ℂ)⁻¹ * u ^ (n + 1) * (g u) ^ 2)
        (((n : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * w ^ n)) * (g w) ^ 2 +
         ((n : ℂ)⁻¹ * w ^ (n + 1)) * (2 * g w * deriv g w)) w := by
      have ha1 : HasDerivAt (fun u : ℂ => (n : ℂ)⁻¹ * u ^ (n + 1))
          ((n : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * w ^ n)) w := by
        simpa using (hasDerivAt_pow (n + 1) w).const_mul (n : ℂ)⁻¹
      have ha2 : HasDerivAt (fun u : ℂ => (g u) ^ 2) (2 * g w * deriv g w) w := by
        have hm : HasDerivAt (fun u : ℂ => g u * g u) (deriv g w * g w + g w * deriv g w) w :=
          hg_at.mul hg_at
        have hfun : (fun u : ℂ => (g u) ^ 2) = fun u => g u * g u := by ext u; ring
        rw [hfun]
        convert hm using 1
        ring
      exact ha1.mul ha2
    have hR_at := hR1_at.sub hH_at
    have hev : (fun u => Qq.eval (Φ u)) =ᶠ[𝓝 w]
        (fun u => (n : ℂ)⁻¹ * u ^ (n + 1) * (g u) ^ 2 - H u) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hw) hQq_eq
    have hd_eq := (hL_deriv.congr_of_eventuallyEq hev.symm).unique hR_at
    rw [← hg_sq w hw] at hd_eq
    have h2g_ne : (2 : ℂ) * g w ≠ 0 := mul_ne_zero two_ne_zero (hg_ne w hw)
    have haC : (a : ℂ) = ((n : ℂ) + 1) / (2 * (n : ℂ)) := by
      dsimp only [a, x]; push_cast; field_simp [hn0]
    have hxC : (x : ℂ) = (n : ℂ)⁻¹ := by dsimp only [x]; simp
    dsimp only [F, E]
    rw [haC, hxC]
    apply mul_left_cancel₀ h2g_ne
    have hcast : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    rw [hcast] at hd_eq
    have h1 : (2 : ℂ) * g w * ((1 / 2 : ℂ) * Qq.derivative.eval (Φ w) * g w) =
        Qq.derivative.eval (Φ w) * (g w) ^ 2 := by ring
    have h2 : (2 : ℂ) * g w *
        ((((n : ℂ) + 1) / (2 * (n : ℂ)) * w ^ n * g w + (n : ℂ)⁻¹ * w ^ (n + 1) * deriv g w) -
          deriv H w / (2 * g w)) =
        (n : ℂ)⁻¹ * (((n : ℂ) + 1) * w ^ n) * (g w) ^ 2 +
          (n : ℂ)⁻¹ * w ^ (n + 1) * (2 * g w * deriv g w) - deriv H w := by
      have hgw_ne : g w ≠ 0 := hg_ne w hw
      field_simp [hn0, hgw_ne]
    rw [h1, h2]
    exact hd_eq
  have hE_bd_ex : ∃ C R_bd : ℝ, 0 ≤ C ∧ ∀ w : ℂ, R_bd ≤ ‖w‖ → ‖E w‖ ≤ C / ‖w‖ ^ 2 := by
    obtain ⟨C_Rq, hC_Rq_nn, hRq_bd⟩ := poly_eval_norm_le_const_mul_pow hRq_deg
    have hΦd_ev := (Metric.tendsto_nhds.mp hΦ_d_tend (1 : ℝ) one_pos)
    rw [Filter.eventually_comap, Filter.eventually_atTop] at hΦd_ev
    obtain ⟨R_d, hR_d⟩ := hΦd_ev
    have hg_ev := (Metric.tendsto_nhds.mp hg_tend (1 / 2 : ℝ) (by norm_num))
    rw [Filter.eventually_comap, Filter.eventually_atTop] at hg_ev
    obtain ⟨R_g, hR_g⟩ := hg_ev
    let M_q1 : ℝ := ∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖
    let R₁ : ℝ := max (max (max r₀ (R0 n q) + 1) (max R_d R_g + 1)) (max (M_q1 + 2) 2)
    have hR₁_gt_r0 : r₀ < R₁ := by
      have : max r₀ (R0 n q) + 1 ≤ R₁ := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith [le_max_left r₀ (R0 n q)]
    have hR₁_ge_2 : 2 ≤ R₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    let C_H : ℝ := C_Rq * 2 ^ (n - 2) * 2 / (n : ℝ)
    have hC_H_nn : 0 ≤ C_H := by positivity
    have hH_bd : ∀ u : ℂ, R₁ ≤ ‖u‖ → ‖H u‖ ≤ C_H / ‖u‖ := by
      intro u hu
      have hu_pos : 0 < ‖u‖ := by linarith
      have hu_r0 : r₀ < ‖u‖ := lt_of_lt_of_le hR₁_gt_r0 hu
      have hu_max : max r₀ (R0 n q) < ‖u‖ := by
        have : max r₀ (R0 n q) + 1 ≤ R₁ := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hΦ_le : ‖Φ u‖ ≤ 2 * ‖u‖ := norm_Phi_le_two_mul hn2 hqm hqd hΦ_Q u hu_max
      have hΦ_ge_1 : 1 ≤ ‖Φ u‖ := by
        by_contra hlt
        push Not at hlt
        have hq_le : ‖q.eval (Φ u)‖ ≤ M_q1 := by
          rw [Polynomial.eval_eq_sum_range, hqd]
          calc ‖∑ k ∈ Finset.range (n + 1), q.coeff k * (Φ u) ^ k‖
              ≤ ∑ k ∈ Finset.range (n + 1), ‖q.coeff k * (Φ u) ^ k‖ := norm_sum_le _ _
            _ = ∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ * ‖Φ u‖ ^ k := by
                simp_rw [norm_mul, norm_pow]
            _ ≤ ∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ * 1 := by
                refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                  (pow_le_one₀ (norm_nonneg _) hlt.le) (norm_nonneg _)
            _ = M_q1 := by simp [M_q1]
        have hu_gt_Mq : M_q1 + 1 < ‖u‖ := by
          have : M_q1 + 2 ≤ R₁ := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hpow_ge : ‖u‖ ≤ ‖u‖ ^ n := le_self_pow₀ (by linarith) (by omega)
        rw [hΦ_Q u hu_r0, norm_pow] at hq_le
        linarith
      have hRq_u : ‖Rq.eval (Φ u)‖ ≤ C_Rq * (2 ^ (n - 2) * ‖u‖ ^ (n - 2)) := by
        calc ‖Rq.eval (Φ u)‖ ≤ C_Rq * ‖Φ u‖ ^ (n - 2) := hRq_bd (Φ u) hΦ_ge_1
          _ ≤ C_Rq * (2 * ‖u‖) ^ (n - 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦ_le _) hC_Rq_nn
          _ = C_Rq * (2 ^ (n - 2) * ‖u‖ ^ (n - 2)) := by rw [mul_pow]
      have hΦd_u : ‖deriv Φ u‖ ≤ 2 := by
        have h1 : R_d ≤ ‖u‖ := by
          have : max R_d R_g + 1 ≤ R₁ := le_trans (le_max_right _ _) (le_max_left _ _)
          linarith [le_max_left R_d R_g]
        have h2 := hR_d ‖u‖ h1 u rfl
        rw [dist_eq_norm] at h2
        have := norm_sub_norm_le (deriv Φ u) 1
        rw [norm_one] at this
        linarith
      dsimp only [H]
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hnum : ‖Rq.eval (Φ u)‖ * ‖deriv Φ u‖ ≤ C_Rq * (2 ^ (n - 2) * ‖u‖ ^ (n - 2)) * 2 :=
        mul_le_mul hRq_u hΦd_u (norm_nonneg _) (by positivity)
      have hden_pos : 0 < (n : ℝ) * ‖u‖ ^ (n - 1) := by positivity
      calc ‖Rq.eval (Φ u)‖ * ‖deriv Φ u‖ / ((n : ℝ) * ‖u‖ ^ (n - 1))
          ≤ C_Rq * (2 ^ (n - 2) * ‖u‖ ^ (n - 2)) * 2 / ((n : ℝ) * ‖u‖ ^ (n - 1)) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ = C_H / ‖u‖ := by
            dsimp only [C_H]
            have hpow : ‖u‖ ^ (n - 1) = ‖u‖ ^ (n - 2) * ‖u‖ := by
              rw [← pow_succ]; congr 1; omega
            rw [hpow]
            field_simp [hn0R, hu_pos.ne', (pow_pos hu_pos (n - 2)).ne']
    refine ⟨4 * C_H, 2 * R₁, by positivity, fun w hw => ?_⟩
    have hw_pos : 0 < ‖w‖ := by linarith
    have hhalf_ge : R₁ ≤ ‖w‖ / 2 := by linarith
    have hball_sub : Metric.closedBall w (‖w‖ / 2) ⊆ U := by
      intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have h1 : ‖w‖ - ‖u‖ ≤ ‖u - w‖ := by
        have := norm_sub_norm_le w u; rw [norm_sub_rev] at this; exact this
      show r₀ < ‖u‖
      linarith
    have hH_dc : DiffContOnCl ℂ H (Metric.ball w (‖w‖ / 2)) :=
      (hH_diff.mono (Metric.closure_ball_subset_closedBall.trans hball_sub)).diffContOnCl
    have hH_sph : ∀ u ∈ Metric.sphere w (‖w‖ / 2), ‖H u‖ ≤ 2 * C_H / ‖w‖ := by
      intro u hu
      rw [Metric.mem_sphere, dist_eq_norm] at hu
      have h1 : ‖w‖ - ‖u‖ ≤ ‖u - w‖ := by
        have := norm_sub_norm_le w u; rw [norm_sub_rev] at this; exact this
      have hu_ge : ‖w‖ / 2 ≤ ‖u‖ := by linarith
      have hu_R1 : R₁ ≤ ‖u‖ := le_trans hhalf_ge hu_ge
      calc ‖H u‖ ≤ C_H / ‖u‖ := hH_bd u hu_R1
        _ ≤ C_H / (‖w‖ / 2) := div_le_div_of_nonneg_left hC_H_nn (by linarith) hu_ge
        _ = 2 * C_H / ‖w‖ := by ring
    have hH'_bd : ‖deriv H w‖ ≤ 4 * C_H / ‖w‖ ^ 2 := by
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < ‖w‖ / 2)
        hH_dc hH_sph
      calc ‖deriv H w‖ ≤ (2 * C_H / ‖w‖) / (‖w‖ / 2) := h
        _ = 4 * C_H / ‖w‖ ^ 2 := by field_simp [hw_pos.ne']; ring
    have hg_ge : 1 / 2 ≤ ‖g w‖ := by
      have h1 : R_g ≤ ‖w‖ := by
        have : max R_d R_g + 1 ≤ R₁ := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith [le_max_right R_d R_g]
      have h2 := hR_g ‖w‖ h1 w rfl
      rw [dist_eq_norm] at h2
      have := norm_sub_norm_le (1 : ℂ) (g w)
      rw [norm_one, norm_sub_rev] at this
      linarith
    dsimp only [E]
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have h2g_ge : 1 ≤ 2 * ‖g w‖ := by linarith
    calc ‖deriv H w‖ / (2 * ‖g w‖)
        ≤ ‖deriv H w‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h2g_ge
      _ = ‖deriv H w‖ := div_one _
      _ ≤ 4 * C_H / ‖w‖ ^ 2 := hH'_bd
  obtain ⟨C_E, R_E, _, hE_bd⟩ := hE_bd_ex
  have hI0 := circleIntegral_g_div_w hr₀ hr₀_lt_r hg_diff hg_tend
  have hIn := circleIntegral_w_pow_g_eq hn2 hqm hqd hr₀ hr₀_lt_r hRbig_r0 hΦ_diff hΦ_left hg_diff hg_log
  have hcm_mem : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U := fun θ => by
    show r₀ < ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr₀_lt_r
  have hcm_ne : ∀ w ∈ Metric.sphere (0 : ℂ) r, w ≠ 0 := fun w hw => by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    exact norm_pos_iff.mp (by linarith)
  have hci_w_inv_F : circleIntegral (fun w => w⁻¹ * F w) 0 r =
      -((b : ℂ) * circleIntegral FQ 0 (R0 n q)) := by
    have hpt : ∀ w ∈ Metric.sphere (0 : ℂ) r,
        w⁻¹ * F w = (-(b : ℂ) * (w ^ (n - 1) * g w) +
          (x : ℂ) * deriv (fun u => u ^ n * g u) w) - (w ^ 1)⁻¹ * E w := by
      intro w hw
      have hw_mem : w ∈ U := by
        rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith
      have hw_ne : w ≠ 0 := hcm_ne w hw
      have hdg : HasDerivAt (fun u => u ^ n * g u)
          (((n : ℂ) * w ^ (n - 1)) * g w + w ^ n * deriv g w) w :=
        (hasDerivAt_pow n w).mul (hg_diff.differentiableAt (hU_open.mem_nhds hw_mem)).hasDerivAt
      rw [hdg.deriv, hF_eq w hw_mem]
      have hpow1 : w⁻¹ * w ^ n = w ^ (n - 1) := by
        have : w ^ n = w * w ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        rw [this, ← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul]
      have hpow2 : w⁻¹ * w ^ (n + 1) = w ^ n := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hw_ne, one_mul]
      have hab : (a : ℂ) - (x : ℂ) * (n : ℂ) = -(b : ℂ) := by
        dsimp only [a, b, x]; push_cast; field_simp [hn0]; ring
      rw [pow_one]
      calc w⁻¹ * (((a : ℂ) * w ^ n * g w + (x : ℂ) * w ^ (n + 1) * deriv g w) - E w)
          = (a : ℂ) * (w⁻¹ * w ^ n) * g w + (x : ℂ) * (w⁻¹ * w ^ (n + 1)) * deriv g w -
              w⁻¹ * E w := by ring
        _ = (a : ℂ) * w ^ (n - 1) * g w + (x : ℂ) * w ^ n * deriv g w - w⁻¹ * E w := by
            rw [hpow1, hpow2]
        _ = (-(b : ℂ) * (w ^ (n - 1) * g w) +
              (x : ℂ) * ((n : ℂ) * w ^ (n - 1) * g w + w ^ n * deriv g w)) - w⁻¹ * E w := by
            linear_combination hab * (w ^ (n - 1) * g w)
    rw [circleIntegral.integral_congr hr_pos.le hpt]
    have hci_1 : CircleIntegrable (fun w => -(b : ℂ) * (w ^ (n - 1) * g w)) 0 r :=
      ((continuousOn_const.mul ((continuousOn_id.pow _).mul hg_diff.continuousOn)).mono
        (fun w hw => by rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith)
        ).circleIntegrable hr_pos.le
    have hci_2 : CircleIntegrable (fun w => (x : ℂ) * deriv (fun u => u ^ n * g u) w) 0 r := by
      have hdiff_wn : DifferentiableOn ℂ (fun u => u ^ n * g u) U :=
        (differentiableOn_id.pow n).mul hg_diff
      exact ((continuousOn_const.mul (hdiff_wn.deriv hU_open).continuousOn).mono
        (fun w hw => by rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith)
        ).circleIntegrable hr_pos.le
    have hci_3 : CircleIntegrable (fun w => (w ^ 1)⁻¹ * E w) 0 r := by
      have hcont : ContinuousOn (fun w => (w ^ 1)⁻¹ * E w) U :=
        ((continuousOn_id.pow 1).inv₀ (fun w hw => pow_ne_zero 1
          (norm_pos_iff.mp (lt_trans (by linarith) hw)))).mul hE_diff.continuousOn
      exact (hcont.mono (fun w hw => by
        rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith)
        ).circleIntegrable hr_pos.le
    have hci_12 : CircleIntegrable (fun w => -(b : ℂ) * (w ^ (n - 1) * g w) +
        (x : ℂ) * deriv (fun u => u ^ n * g u) w) 0 r := hci_1.add hci_2
    rw [circleIntegral.integral_sub hci_12 hci_3,
      circleIntegral.integral_add hci_1 hci_2,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral_deriv_eq_zero (by linarith) hr₀_lt_r (f := fun u => u ^ n * g u) ((differentiableOn_id.pow n).mul hg_diff),
      circleIntegral_err_eq_zero hr₀ hr₀_lt_r hE_diff hE_bd 1,
      hIn]
    ring
  have hci_wn_F : circleIntegral (fun w => (w ^ (n + 1))⁻¹ * F w) 0 r =
      2 * Real.pi * Complex.I * (a : ℂ) := by
    have hpt : ∀ w ∈ Metric.sphere (0 : ℂ) r,
        (w ^ (n + 1))⁻¹ * F w =
          ((a : ℂ) * (w⁻¹ * g w) + (x : ℂ) * deriv g w) - (w ^ (n + 1))⁻¹ * E w := by
      intro w hw
      have hw_mem : w ∈ U := by
        rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith
      have hw_ne : w ≠ 0 := hcm_ne w hw
      rw [hF_eq w hw_mem]
      have h1 : (w ^ (n + 1))⁻¹ * w ^ n = w⁻¹ := by
        rw [pow_succ', mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hw_ne), mul_one]
      have h2 : (w ^ (n + 1))⁻¹ * w ^ (n + 1) = 1 :=
        inv_mul_cancel₀ (pow_ne_zero (n + 1) hw_ne)
      calc (w ^ (n + 1))⁻¹ * (((a : ℂ) * w ^ n * g w + (x : ℂ) * w ^ (n + 1) * deriv g w) - E w)
          = (a : ℂ) * ((w ^ (n + 1))⁻¹ * w ^ n) * g w +
              (x : ℂ) * ((w ^ (n + 1))⁻¹ * w ^ (n + 1)) * deriv g w -
              (w ^ (n + 1))⁻¹ * E w := by ring
        _ = ((a : ℂ) * (w⁻¹ * g w) + (x : ℂ) * deriv g w) - (w ^ (n + 1))⁻¹ * E w := by
            rw [h1, h2]; ring
    rw [circleIntegral.integral_congr hr_pos.le hpt]
    have hci_1 : CircleIntegrable (fun w => (a : ℂ) * (w⁻¹ * g w)) 0 r := by
      have hcont : ContinuousOn (fun w => (a : ℂ) * (w⁻¹ * g w)) U :=
        continuousOn_const.mul ((continuousOn_id.inv₀ (fun w hw =>
          norm_pos_iff.mp (lt_trans (by linarith) hw))).mul hg_diff.continuousOn)
      exact (hcont.mono (fun w hw => by
        rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith)
        ).circleIntegrable hr_pos.le
    have hci_2 : CircleIntegrable (fun w => (x : ℂ) * deriv g w) 0 r :=
      ((continuousOn_const.mul (hg_diff.deriv hU_open).continuousOn).mono
        (fun w hw => by rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith)
        ).circleIntegrable hr_pos.le
    have hci_3 : CircleIntegrable (fun w => (w ^ (n + 1))⁻¹ * E w) 0 r := by
      have hcont : ContinuousOn (fun w => (w ^ (n + 1))⁻¹ * E w) U :=
        ((continuousOn_id.pow (n + 1)).inv₀ (fun w hw => pow_ne_zero (n + 1)
          (norm_pos_iff.mp (lt_trans (by linarith) hw)))).mul hE_diff.continuousOn
      exact (hcont.mono (fun w hw => by
        rw [Metric.mem_sphere, dist_zero_right] at hw; show r₀ < ‖w‖; linarith)
        ).circleIntegrable hr_pos.le
    have hci_12 : CircleIntegrable (fun w => (a : ℂ) * (w⁻¹ * g w) + (x : ℂ) * deriv g w) 0 r :=
      hci_1.add hci_2
    rw [circleIntegral.integral_sub hci_12 hci_3,
      circleIntegral.integral_add hci_1 hci_2,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      hI0, circleIntegral_deriv_eq_zero (by linarith) hr₀_lt_r hg_diff,
      circleIntegral_err_eq_zero hr₀ hr₀_lt_r hE_diff hE_bd (n + 1)]
    ring
  let h : ℝ → ℂ := fun θ => starRingEnd ℂ (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  have hF_diff : DifferentiableOn ℂ F U := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun u => (1 / 2 : ℂ) * Qq.derivative.eval (Φ u)) w :=
      (differentiableAt_const _).mul
        ((Qq.derivative.differentiableAt).comp w (hΦ_diff.differentiableAt (hU_open.mem_nhds hw)))
    exact (h1.mul (hg_diff.differentiableAt (hU_open.mem_nhds hw))).differentiableWithinAt
  have hh_cont : Continuous h :=
    Complex.continuous_conj.comp (hF_diff.continuousOn.comp_continuous (by fun_prop) hcm_mem)
  have hbessel := bessel_two_terms (by omega : 1 ≤ n) hh_cont
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  have hc0_norm : ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ‖ ^ 2 =
      b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2 := by
    have hconj_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ =
        starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
          F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      simpa [h] using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (f := fun θ : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (a := 0) (b := 2 * Real.pi)
        ((hF_diff.continuousOn.comp_continuous (by fun_prop) hcm_mem).intervalIntegrable _ _))
    have hci : circleIntegral (fun w => w⁻¹ * F w) 0 r =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      unfold circleIntegral
      have hpt : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
          ((circleMap 0 r θ)⁻¹ * F (circleMap 0 r θ)) =
          Complex.I * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        intro θ
        have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
        simp only [circleMap, zero_add, deriv_circleMap, smul_eq_mul]
        calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
                F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              (Complex.I * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by ring
          _ = Complex.I * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              rw [mul_inv_cancel₀ hne, one_mul]
      simp_rw [hpt]
      exact intervalIntegral.integral_const_mul _ _
    rw [hconj_int, norm_mul, norm_inv, h2pi_norm, Complex.norm_conj]
    have hnorm_I : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ‖circleIntegral (fun w => w⁻¹ * F w) 0 r‖ := by
      rw [hci, norm_mul, Complex.norm_I, one_mul]
    rw [hnorm_I, hci_w_inv_F, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      inv_mul_eq_div, mul_div_assoc, mul_pow, sq_abs]
  have hcn_norm : ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      a ^ 2 * r ^ (2 * n) := by
    have hconj_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
        starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi),
          F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
      have hpt : ∀ θ : ℝ, h θ * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) =
          starRingEnd ℂ (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
        intro θ
        simp only [h, map_mul, ← Complex.exp_conj]
        congr 2
        simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
      simp_rw [hpt]
      have hcont_in : Continuous (fun θ : ℝ =>
          F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) :=
        (hF_diff.continuousOn.comp_continuous (by fun_prop) hcm_mem).mul (by fun_prop)
      exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hcont_in.intervalIntegrable _ _)
    have hci : circleIntegral (fun w => (w ^ (n + 1))⁻¹ * F w) 0 r =
        Complex.I * ((r : ℂ) ^ n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
      unfold circleIntegral
      have hpt : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
          (((circleMap 0 r θ) ^ (n + 1))⁻¹ * F (circleMap 0 r θ)) =
          (Complex.I * ((r : ℂ) ^ n)⁻¹) *
            (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
        intro θ
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        have hne : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hrC hexp_ne
        have hexp_pow : (Complex.exp ((θ : ℂ) * Complex.I) ^ n)⁻¹ =
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
        simp only [circleMap, zero_add, deriv_circleMap, smul_eq_mul]
        have hinv_pow : (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))⁻¹ =
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
              (((r : ℂ) ^ n)⁻¹ * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by
          simp only [pow_succ', mul_pow, mul_inv, hexp_pow]
        rw [hinv_pow]
        have hc : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = 1 :=
          mul_inv_cancel₀ hne
        calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
              ((((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ *
                (((r : ℂ) ^ n)⁻¹ * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)))) *
                F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              ((Complex.I * ((r : ℂ) ^ n)⁻¹) *
                (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)))) := by ring
          _ = (Complex.I * ((r : ℂ) ^ n)⁻¹) *
                (F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))) := by rw [hc, one_mul]
      simp_rw [hpt]
      exact intervalIntegral.integral_const_mul _ _
    rw [hconj_int, norm_mul, norm_inv, h2pi_norm, Complex.norm_conj]
    have hnorm_ci := congrArg norm hci
    rw [hci_wn_F] at hnorm_ci
    have hnorm_lhs : ‖2 * Real.pi * Complex.I * (a : ℂ)‖ = 2 * Real.pi * |a| := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, h2pi_norm,
        Complex.norm_real, Real.norm_eq_abs]
    have hnorm_rhs : ‖Complex.I * ((r : ℂ) ^ n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ =
        (r ^ n)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_lhs, hnorm_rhs] at hnorm_ci
    have hint_norm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))‖ = 2 * Real.pi * |a| * r ^ n := by
      have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
      rw [inv_mul_eq_div, eq_div_iff hrn_pos.ne'] at hnorm_ci
      linarith
    rw [hint_norm]
    have hsimp : (2 * Real.pi)⁻¹ * (2 * Real.pi * |a| * r ^ n) = |a| * r ^ n := by
      field_simp [hpi_pos.ne']
    rw [hsimp, mul_pow, sq_abs, ← pow_mul, mul_comm n 2]
  rw [hc0_norm, hcn_norm] at hbessel
  have hmul_r := mul_le_mul_of_nonneg_left hbessel hr_pos.le
  have hrhs_eq : r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h θ‖ ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖(1 / 2 : ℂ) * Qq.derivative.eval (Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ^ 2 *
        ‖deriv (fun t : ℝ => Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) θ‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hw_mem : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U := hcm_mem θ
    have hγ_deriv : HasDerivAt (fun t : ℝ => Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (deriv Φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
        have hc := hasDerivAt_circleMap 0 r θ
        convert hc using 1
        · ext t; simp [circleMap]
        · simp [circleMap]
      have hcomp := (hΦ_diff.differentiableAt (hU_open.mem_nhds hw_mem)).hasDerivAt.scomp θ h1
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
    rw [hγ_deriv.deriv]
    dsimp only [h, F]
    simp only [Complex.norm_conj, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, ← hg_sq _ hw_mem, norm_pow]
    ring
  rw [hrhs_eq] at hmul_r
  refine ⟨r₀, Φ, hr₀, hr₀_lt_r, hΦ_diff, hΦ_Q, hΦ_inj, ?_⟩
  linarith


private lemma lintegral_union_ae_disj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : MeasurableSet t) (hst : μ (s ∩ t) = 0) (f : α → ℝ≥0∞) :
    ∫⁻ x in s ∪ t, f x ∂μ = (∫⁻ x in s, f x ∂μ) + ∫⁻ x in t, f x ∂μ := by
  have h1 : ∫⁻ x in s ∪ t, f x ∂μ = (∫⁻ x in s \ t, f x ∂μ) + ∫⁻ x in t, f x ∂μ := by
    rw [← Set.diff_union_self, lintegral_union ht disjoint_sdiff_left]
  have h2 : ∫⁻ x in s, f x ∂μ = ∫⁻ x in s \ t, f x ∂μ := by
    have hsplit := lintegral_add_compl f ht (μ := μ.restrict s)
    rw [Measure.restrict_restrict ht, Set.inter_comm, setLIntegral_measure_zero _ _ hst, zero_add,
      Measure.restrict_restrict ht.compl, Set.inter_comm, ← Set.diff_eq] at hsplit
    exact hsplit.symm
  rw [h1, h2]

/- ### Exterior coeff k=1 Section 3: Weighted 1D area formula, weighted Crofton, and weighted Hausdorff bound -/

private lemma weighted_area_formula_real {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, f' x ≠ 0 → HasStrictDerivAt f (f' x) x)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ y, g y = ∑' x : {x : ℝ // x ∈ s ∧ f x = y}, w x.1) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |f' x| * w x := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x)
  have hLdet : ∀ x, (L x).det = f' x := fun x => det_smulRight_real (f' x)
  have hfd : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x := fun x hx => (hd x hx).hasFDerivWithinAt
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact empty_ne_univ this
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℝ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, f' x ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hne
    rw [iUnion_disjointed]
    have hdet : (L x).det ≠ 0 := by rw [hLdet]; exact hne
    let Llin := LinearMap.equivOfDetNeZero (L x : ℝ →ₗ[ℝ] ℝ) hdet
    let Lc : ℝ ≃L[ℝ] ℝ := Llin.toContinuousLinearEquiv
    have hL : (Lc : ℝ →L[ℝ] ℝ) = L x := by ext; rfl
    have hst' : HasStrictFDerivAt f (Lc : ℝ →L[ℝ] ℝ) x := hL ▸ (hst x hx hne).hasStrictFDerivAt
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source
      (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (L x).det = 0 := by
    intro x hx
    rw [hLdet]
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hfd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (f '' (s ∩ D n)).indicator (fun y => w (Function.invFunOn f (s ∩ D n) y))
  have hinv_eq : ∀ n, ∀ x ∈ s ∩ D n, Function.invFunOn f (s ∩ D n) (f x) = x := by
    intro n x hx
    have hmem : Function.invFunOn f (s ∩ D n) (f x) ∈ s ∩ D n :=
      Function.invFunOn_mem ⟨x, hx, rfl⟩
    have heq : f (Function.invFunOn f (s ∩ D n) (f x)) = f x :=
      Function.invFunOn_eq ⟨x, hx, rfl⟩
    exact inj n hmem hx heq
  have hgn_meas : ∀ n, Measurable (gn n) := by
    intro n A hA
    have hpre : gn n ⁻¹' A =
        (if (0 : ℝ≥0∞) ∈ A then (f '' (s ∩ D n))ᶜ else ∅) ∪
        f '' ((s ∩ D n) ∩ w ⁻¹' A) := by
      ext y
      by_cases hy : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hy
        simp only [Set.mem_preimage, gn, Set.indicator_of_mem (Set.mem_image_of_mem f hx),
          hinv_eq n x hx, Set.mem_union, Set.mem_image, Set.mem_inter_iff]
        constructor
        · intro hwx; exact Or.inr ⟨x, ⟨hx, hwx⟩, rfl⟩
        · rintro (h | ⟨x', ⟨hx', hwx'⟩, hfx'⟩)
          · split_ifs at h with h0
            · exact absurd (Set.mem_image_of_mem f hx) h
            · exact False.elim h
          · rwa [← inj n hx' hx hfx']
      · simp only [Set.mem_preimage, gn, Set.indicator_of_notMem hy, Set.mem_union]
        constructor
        · intro h0; left; rw [if_pos h0]; exact hy
        · rintro (h | ⟨x, ⟨hx, _⟩, rfl⟩)
          · split_ifs at h with h0
            · exact h0
            · exact False.elim h
          · exact absurd (Set.mem_image_of_mem f hx) hy
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact (himm n).compl
      · exact MeasurableSet.empty
    · exact measurable_image_of_fderivWithin ((hs.inter (hDm n)).inter (hw hA))
        (fun x hx => (hfd x hx.1.1).mono (inter_subset_left.trans inter_subset_left))
        ((inj n).mono inter_subset_left)
  refine ⟨fun y => ∑' n, gn n y, Measurable.tsum hgn_meas, ?_, ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hmem_D : ∀ x : {x : ℝ // x ∈ s ∧ f x = y}, ∃ n : ℕ, x.1 ∈ D n := by
      intro x
      by_contra hnot
      push Not at hnot
      have hx0 : x.1 ∈ s0 := ⟨x.2.1, by simp [Set.mem_iUnion, hnot]⟩
      exact hy ⟨x.1, hx0, x.2.2⟩
    let idx : {x : ℝ // x ∈ s ∧ f x = y} → ℕ := fun x => Classical.choose (hmem_D x)
    have hidx : ∀ x : {x : ℝ // x ∈ s ∧ f x = y}, x.1 ∈ D (idx x) :=
      fun x => Classical.choose_spec (hmem_D x)
    have hidx_inj : Function.Injective idx := by
      intro x₁ x₂ heq
      apply Subtype.ext
      have h1 : x₁.1 ∈ s ∩ D (idx x₁) := ⟨x₁.2.1, hidx x₁⟩
      have h2 : x₂.1 ∈ s ∩ D (idx x₁) := ⟨x₂.2.1, heq ▸ hidx x₂⟩
      exact inj (idx x₁) h1 h2 (x₁.2.2.trans x₂.2.2.symm)
    have hgn_val : ∀ n, gn n y = ∑' x : {x : {x : ℝ // x ∈ s ∧ f x = y} // idx x = n}, w x.1.1 := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x₀, hx₀, rfl⟩ := hyn
        have hx₀_sub : x₀ ∈ s ∧ f x₀ = f x₀ := ⟨hx₀.1, rfl⟩
        let a₀ : {x : ℝ // x ∈ s ∧ f x = f x₀} := ⟨x₀, hx₀_sub⟩
        have hidx_a₀ : idx a₀ = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hDd hne) (hidx a₀) hx₀.2
        have huniq : ∀ z : {x : {x : ℝ // x ∈ s ∧ f x = f x₀} // idx x = n},
            z = ⟨a₀, hidx_a₀⟩ := by
          intro z
          apply Subtype.ext
          exact hidx_inj (z.2.trans hidx_a₀.symm)
        rw [tsum_eq_single ⟨a₀, hidx_a₀⟩ (fun z hz => absurd (huniq z) hz)]
        simp only [gn, Set.indicator_of_mem (Set.mem_image_of_mem f hx₀), hinv_eq n x₀ hx₀]
        rfl
      · have hempty : IsEmpty {x : {x : ℝ // x ∈ s ∧ f x = y} // idx x = n} :=
          ⟨fun z => hyn ⟨z.1.1, ⟨z.1.2.1, by have h := hidx z.1; rw [z.2] at h; exact h⟩, z.1.2.2⟩⟩
        rw [tsum_empty]
        simp only [gn, Set.indicator_of_notMem hyn]
    simp_rw [hgn_val]
    exact (ENNReal.tsum_fiberwise (fun x : {x : ℝ // x ∈ s ∧ f x = y} => w x.1) idx)
  · rw [lintegral_tsum fun n => (hgn_meas n).aemeasurable]
    have hpiece : ∀ n, ∫⁻ y, gn n y = ∫⁻ x in s ∩ D n, ENNReal.ofReal |f' x| * w x := by
      intro n
      have h1 : ∫⁻ y, gn n y =
          ∫⁻ y in f '' (s ∩ D n), (fun y => w (Function.invFunOn f (s ∩ D n) y)) y := by
        rw [lintegral_indicator (himm n)]
      rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hs.inter (hDm n))
        (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)]
      refine setLIntegral_congr_fun (hs.inter (hDm n)) fun x hx => ?_
      rw [hLdet, hinv_eq n x hx]
    simp_rw [hpiece]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |f' x| * w x = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by
          have := hs0 x hx; rw [hLdet] at this; simp [this])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    intro i j hij
    exact (hDd hij).mono inter_subset_right inter_subset_right

private lemma weighted_lintegral_curve_proj {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ t ∈ s, HasStrictDerivAt γ (γ' t) t)
    {W : ℂ → ℝ} (hW_cont : Continuous W) (hγ_cont : ContinuousOn γ s) (θ : ℝ) :
    AEMeasurable (fun h : ℝ =>
      ∑' t : {t : ℝ // t ∈ s ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h},
        ENNReal.ofReal (W (γ t.1))) volume ∧
    ∫⁻ h : ℝ,
      (∑' t : {t : ℝ // t ∈ s ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h},
        ENNReal.ofReal (W (γ t.1))) =
      ∫⁻ t in s, ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' t).im| *
        ENNReal.ofReal (W (γ t)) := by
  let f : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im
  let f' : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' t).im
  have hst : ∀ t ∈ s, HasStrictDerivAt f (f' t) t := by
    intro t ht
    have h1 : HasStrictDerivAt (fun u : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) * γ u)
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ' t) t :=
      (hγ t ht).const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
    exact Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt t h1
  let w : ℝ → ℝ≥0∞ := s.indicator (fun t => ENNReal.ofReal (W (γ t)))
  have hw_meas : Measurable w := by
    have hcont_on : ContinuousOn (fun t => ENNReal.ofReal (W (γ t))) s :=
      ENNReal.continuous_ofReal.comp_continuousOn (hW_cont.comp_continuousOn hγ_cont)
    classical
    refine measurable_of_isOpen fun U hU => ?_
    have hpre : w ⁻¹' U = (if (0 : ℝ≥0∞) ∈ U then sᶜ else ∅) ∪
        (s ∩ (fun t => ENNReal.ofReal (W (γ t))) ⁻¹' U) := by
      ext t
      by_cases ht : t ∈ s
      · simp [w, ht]
      · simp only [Set.mem_preimage, w, Set.indicator_of_notMem ht, Set.mem_union,
          Set.mem_inter_iff, ht, false_and, or_false]
        split_ifs with h0
        · exact ⟨fun _ => ht, fun _ => h0⟩
        · exact ⟨fun h => absurd h h0, False.elim⟩
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact hs.compl
      · exact MeasurableSet.empty
    · obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hcont_on U hU
      have hEq : s ∩ (fun t => ENNReal.ofReal (W (γ t))) ⁻¹' U = s ∩ V := by
        rw [Set.inter_comm, hV_eq, Set.inter_comm]
      rw [hEq]
      exact hs.inter hV_open.measurableSet
  obtain ⟨g, hgm, hgae, hge⟩ := weighted_area_formula_real hs
    (fun t ht => (hst t ht).hasDerivAt.hasDerivWithinAt)
    (fun t ht _ => hst t ht) hw_meas
  have hgae' : g =ᵐ[volume] fun h : ℝ =>
      ∑' t : {t : ℝ // t ∈ s ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h},
        ENNReal.ofReal (W (γ t.1)) := by
    filter_upwards [hgae] with h hh
    rw [hh]
    refine tsum_congr fun t => ?_
    simp only [w, Set.indicator_of_mem t.2.1]
  refine ⟨hgm.aemeasurable.congr hgae', ?_⟩
  rw [← lintegral_congr_ae hgae', hge]
  refine setLIntegral_congr_fun hs fun t ht => ?_
  simp only [w, f', Set.indicator_of_mem ht]

private lemma weighted_crofton_1d_curve {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ t ∈ s, HasStrictDerivAt γ (γ' t) t)
    (hγ_cont : ContinuousOn γ s) (hγ'_cont : ContinuousOn γ' s)
    {W : ℂ → ℝ} (hW_cont : Continuous W) (hW_nn : ∀ z, 0 ≤ W z) :
    AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ,
      ∑' t : {t : ℝ // t ∈ s ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h},
        ENNReal.ofReal (W (γ t.1))) (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ,
        (∑' t : {t : ℝ // t ∈ s ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h},
          ENNReal.ofReal (W (γ t.1))) =
      2 * ∫⁻ t in s, ENNReal.ofReal (W (γ t) * ‖γ' t‖) := by
  simp_rw [fun θ => (weighted_lintegral_curve_proj hs hγ hW_cont hγ_cont θ).2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im| *
        ENNReal.ofReal (W (γ p.2)))
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s)) := by
    have hcont_re : ContinuousOn (fun p : ℝ × ℝ =>
        |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im| * W (γ p.2))
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      refine ContinuousOn.mul ?_ ?_
      · refine (continuous_abs : Continuous (abs : ℝ → ℝ)).comp_continuousOn ?_
        refine Complex.continuous_im.comp_continuousOn ?_
        refine ContinuousOn.mul ?_
          (hγ'_cont.comp (continuousOn_snd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ) _) fun p hp => hp.2)
        exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))).neg.mul
            (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I)))).continuousOn
      · exact hW_cont.comp_continuousOn
          (hγ_cont.comp (continuousOn_snd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ) _) fun p hp => hp.2)
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im| *
          ENNReal.ofReal (W (γ p.2)))
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      (ENNReal.continuous_ofReal.comp_continuousOn hcont_re).congr fun _ _ =>
        (ENNReal.ofReal_mul (abs_nonneg _)).symm
    have hprod_meas : MeasurableSet ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      measurableSet_Ioo.prod hs
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hrest]
    exact hcont.aemeasurable hprod_meas
  refine ⟨hmeas.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ t : ℝ,
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' t).im| *
          ENNReal.ofReal (W (γ t)) =
      2 * ENNReal.ofReal (W (γ t) * ‖γ' t‖) := by
    intro t
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_abs_im_exp_neg_mul,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc,
      ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖γ' t‖]
  simp_rw [hinner]
  rw [lintegral_const_mul' 2 _ (by simp)]

private lemma weighted_hausdorff_one_image_Icc_le {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Icc a b)) (hinj : InjOn γ (Icc a b))
    {W : ℂ → ℝ} (hW_cont : Continuous W) (hW_nn : ∀ z, 0 ≤ W z) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (W (γ t) * ‖γ' t‖) ≤
      ∫⁻ z in γ '' Icc a b, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hWγ_cont : ContinuousOn (fun t => W (γ t)) (Icc a b) :=
    hW_cont.comp_continuousOn hγ_cont
  have hWγ_uc : UniformContinuousOn (fun t => W (γ t)) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hWγ_cont
  have hlen_lt_top : (μH[1] : Measure ℂ) (γ '' Icc a b) < ⊤ := by
    rw [hausdorffMeasure_one_image_Icc_eq hab hinj hγ hγ'_cont]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Icc (g := fun _ => ENNReal.ofReal B)
      (fun t ht => ENNReal.ofReal_le_ofReal (hB t ht))) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let L : ℝ := ((μH[1] : Measure ℂ) (γ '' Icc a b)).toReal
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_eq : (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal hlen_lt_top.ne).symm
  let ε' : ℝ := (ε : ℝ) / (L + 1)
  have hε_pos : 0 < ε' := div_pos (NNReal.coe_pos.mpr hε) (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hWγ_uc ε' hε_pos
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hM_pos : 0 < M := by
    have : 0 < (b - a) / δ := div_pos (by linarith) hδ_pos
    have : (0 : ℝ) < (M : ℝ) := lt_trans this hM_gt
    exact_mod_cast this
  have hstep_lt : (b - a) / (M : ℝ) < δ := by
    have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [div_lt_iff₀ hM_posR]
    have := (div_lt_iff₀ hδ_pos).mp hM_gt
    linarith
  let I : ℕ → Set ℝ := fun j => Icc (gridPt a b M j) (gridPt a b M (j + 1))
  have hpiece : ∀ j ∈ Finset.range M,
      ∫⁻ t in I j, ENNReal.ofReal (W (γ t) * ‖γ' t‖) ≤
        (∫⁻ z in γ '' I j, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ)) +
          ENNReal.ofReal ε' * (μH[1] : Measure ℂ) (γ '' I j) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hI_sub : I j ⊆ Icc a b := gridPt_Icc_subset hab hM_pos hj'
    have hI_le : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hI_ne : (I j).Nonempty := ⟨gridPt a b M j, left_mem_Icc.mpr hI_le⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn hI_ne (hWγ_cont.mono hI_sub)
    have hW_ub : ∀ t ∈ I j, W (γ t) ≤ W (γ t₀) + ε' := by
      intro t ht
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlen : gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) :=
          gridPt_sub_succ a b M j
        constructor <;> linarith [ht.1, ht.2, ht₀_mem.1, ht₀_mem.2]
      have hW_dist := hδ t (hI_sub ht) t₀ (hI_sub ht₀_mem) hdist
      rw [Real.dist_eq, abs_lt] at hW_dist
      linarith [hW_dist.2]
    have h1 : ∫⁻ t in I j, ENNReal.ofReal (W (γ t) * ‖γ' t‖) ≤
        ENNReal.ofReal (W (γ t₀) + ε') * ∫⁻ t in I j, ENNReal.ofReal ‖γ' t‖ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      rw [← ENNReal.ofReal_mul (by linarith [hW_nn (γ t₀)])]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hW_ub t ht) (norm_nonneg _))
    have h2 : ∫⁻ t in I j, ENNReal.ofReal ‖γ' t‖ = (μH[1] : Measure ℂ) (γ '' I j) :=
      (hausdorffMeasure_one_image_Icc_eq hI_le (hinj.mono hI_sub)
        (fun t ht => hγ t (hI_sub ht)) (hγ'_cont.mono hI_sub)).symm
    have h3 : ENNReal.ofReal (W (γ t₀)) * (μH[1] : Measure ℂ) (γ '' I j) ≤
        ∫⁻ z in γ '' I j, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
      rw [← setLIntegral_const]
      have hmeas_img : MeasurableSet (γ '' I j) :=
        (isCompact_Icc.image_of_continuousOn (hγ_cont.mono hI_sub)).isClosed.measurableSet
      refine setLIntegral_mono' hmeas_img fun z hz => ?_
      obtain ⟨t, ht, rfl⟩ := hz
      exact ENNReal.ofReal_le_ofReal (ht₀_min ht)
    rw [h2, ENNReal.ofReal_add (hW_nn _) hε_pos.le, add_mul] at h1
    exact le_trans h1 (add_le_add_left h3 _)
  -- Sum over j ∈ Finset.range M
  have hsum_lhs : ∫⁻ t in Icc a b, ENNReal.ofReal (W (γ t) * ‖γ' t‖) ≤
      ∑ j ∈ Finset.range M, ∫⁻ t in I j, ENNReal.ofReal (W (γ t) * ‖γ' t‖) := by
    rw [Icc_eq_biUnion_grid hab hM_pos]
    have hbi : ∀ s : Finset ℕ,
        ∫⁻ t in ⋃ j ∈ s, I j, ENNReal.ofReal (W (γ t) * ‖γ' t‖) ≤
          ∑ j ∈ s, ∫⁻ t in I j, ENNReal.ofReal (W (γ t) * ‖γ' t‖) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hks ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hks]
        exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    exact hbi (Finset.range M)
  -- RHS: pairwise intersections of γ '' I j are finite, hence μH[1]-null
  have hsum_rhs_int : ∑ j ∈ Finset.range M,
        ∫⁻ z in γ '' I j, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in γ '' Icc a b, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
    have hunion : γ '' Icc a b = ⋃ j ∈ Finset.range M, γ '' I j := by
      rw [Icc_eq_biUnion_grid hab hM_pos, Set.image_iUnion₂]
    rw [hunion]
    have hmeas_I : ∀ j ∈ Finset.range M, MeasurableSet (γ '' I j) := fun j hj =>
      (isCompact_Icc.image_of_continuousOn
        (hγ_cont.mono (gridPt_Icc_subset hab hM_pos (Finset.mem_range.mp hj)))).isClosed.measurableSet
    have hae_disj : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j →
        (μH[1] : Measure ℂ) (γ '' I i ∩ γ '' I j) = 0 := by
      intro i hi j hj hne
      have hsub_inter : γ '' I i ∩ γ '' I j ⊆ γ '' (I i ∩ I j) := by
        rintro z ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, h2⟩⟩
        have ht_eq : t₁ = t₂ :=
          hinj (gridPt_Icc_subset hab hM_pos (Finset.mem_range.mp hi) ht₁)
            (gridPt_Icc_subset hab hM_pos (Finset.mem_range.mp hj) ht₂) h2.symm
        exact ⟨t₁, ⟨ht₁, ht_eq ▸ ht₂⟩, rfl⟩
      have hfin : (I i ∩ I j).Finite := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : I i ∩ I j ⊆ {gridPt a b M (i + 1)} := by
            intro t ⟨hti, htj⟩
            have h1 : gridPt a b M (i + 1) ≤ gridPt a b M j := gridPt_mono hab M (by omega)
            have : t = gridPt a b M (i + 1) := le_antisymm hti.2 (le_trans h1 htj.1)
            exact this
          exact (Set.finite_singleton _).subset hsub
        · have hsub : I i ∩ I j ⊆ {gridPt a b M (j + 1)} := by
            intro t ⟨hti, htj⟩
            have h1 : gridPt a b M (j + 1) ≤ gridPt a b M i := gridPt_mono hab M (by omega)
            have : t = gridPt a b M (j + 1) := le_antisymm htj.2 (le_trans h1 hti.1)
            exact this
          exact (Set.finite_singleton _).subset hsub
      exact measure_mono_null hsub_inter (hausdorffMeasure_one_finite_eq_zero (hfin.image γ))
    -- Induction on Finset s ⊆ Finset.range M
    have hind : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.range M) →
        ∑ j ∈ s, ∫⁻ z in γ '' I j, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) =
        ∫⁻ z in ⋃ j ∈ s, γ '' I j, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert k s hks ih =>
        intro hs_sub
        rw [Finset.sum_insert hks, ih (fun j hj => hs_sub j (Finset.mem_insert_of_mem hj))]
        have hdisj_ae : AEDisjoint (μH[1] : Measure ℂ) (γ '' I k) (⋃ j ∈ s, γ '' I j) := by
          show (μH[1] : Measure ℂ) (γ '' I k ∩ ⋃ j ∈ s, γ '' I j) = 0
          rw [Set.inter_iUnion₂]
          refine measure_biUnion_null_iff s.countable_toSet |>.mpr fun j hj => ?_
          exact hae_disj k (hs_sub k (Finset.mem_insert_self k s)) j
            (hs_sub j (Finset.mem_insert_of_mem hj)) (fun h => hks (h ▸ hj))
        have hm1 : MeasurableSet (γ '' I k) := hmeas_I k (hs_sub k (Finset.mem_insert_self k s))
        have hm2 : MeasurableSet (⋃ j ∈ s, γ '' I j) :=
          Finset.measurableSet_biUnion s fun j hj => hmeas_I j (hs_sub j (Finset.mem_insert_of_mem hj))
        rw [Finset.set_biUnion_insert, lintegral_union_ae_disj hm2 hdisj_ae]
    exact hind (Finset.range M) (fun _ h => h)
  have hsum_rhs_len : ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' I j) =
      (μH[1] : Measure ℂ) (γ '' Icc a b) := by
    have h1 := hsum_rhs_int
    -- Same proof with W = 1, or directly via hausdorffMeasure_one_image_Icc_eq!
    have hterm : ∀ j ∈ Finset.range M,
        (μH[1] : Measure ℂ) (γ '' I j) = ∫⁻ t in I j, ENNReal.ofReal ‖γ' t‖ := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      exact hausdorffMeasure_one_image_Icc_eq (gridPt_mono hab M (Nat.le_succ j))
        (hinj.mono (gridPt_Icc_subset hab hM_pos hj'))
        (fun t ht => hγ t (gridPt_Icc_subset hab hM_pos hj' ht))
        (hγ'_cont.mono (gridPt_Icc_subset hab hM_pos hj'))
    rw [Finset.sum_congr rfl hterm, hausdorffMeasure_one_image_Icc_eq hab hinj hγ hγ'_cont]
    have hind : ∀ k ≤ M,
        ∑ j ∈ Finset.range k, ∫⁻ t in I j, ENNReal.ofReal ‖γ' t‖ =
        ∫⁻ t in Icc a (gridPt a b M k), ENNReal.ofReal ‖γ' t‖ := by
      intro k
      induction k with
      | zero => intro _; simp [gridPt_zero]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega)]
        have hle1 : a ≤ gridPt a b M k := by
          simpa [gridPt_zero] using gridPt_mono hab M (Nat.zero_le k)
        have hle2 : gridPt a b M k ≤ gridPt a b M (k + 1) := gridPt_mono hab M (Nat.le_succ k)
        have hun : Icc a (gridPt a b M (k + 1)) = Icc a (gridPt a b M k) ∪ I k :=
          (Set.Icc_union_Icc_eq_Icc hle1 hle2).symm
        have hdisj : AEDisjoint volume (Icc a (gridPt a b M k)) (I k) := by
          show volume (Icc a (gridPt a b M k) ∩ I k) = 0
          have hsub : Icc a (gridPt a b M k) ∩ I k ⊆ {gridPt a b M k} := by
            intro t ⟨ht1, ht2⟩; exact le_antisymm ht1.2 ht2.1
          exact measure_mono_null hsub (Real.volume_singleton)
        rw [hun, lintegral_union_ae_disj measurableSet_Icc hdisj]
    rw [hind M le_rfl, gridPt_end a b hM_pos]
  calc ∫⁻ t in Icc a b, ENNReal.ofReal (W (γ t) * ‖γ' t‖)
      ≤ ∑ j ∈ Finset.range M, ∫⁻ t in I j, ENNReal.ofReal (W (γ t) * ‖γ' t‖) := hsum_lhs
    _ ≤ ∑ j ∈ Finset.range M,
          ((∫⁻ z in γ '' I j, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ)) +
            ENNReal.ofReal ε' * (μH[1] : Measure ℂ) (γ '' I j)) :=
        Finset.sum_le_sum hpiece
    _ = (∑ j ∈ Finset.range M, ∫⁻ z in γ '' I j, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ)) +
          ENNReal.ofReal ε' * ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' I j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∫⁻ z in γ '' Icc a b, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ)) +
          ENNReal.ofReal ε' * (μH[1] : Measure ℂ) (γ '' Icc a b) := by
        rw [hsum_rhs_int, hsum_rhs_len]
    _ ≤ (∫⁻ z in γ '' Icc a b, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ)) + (ε : ℝ≥0∞) := by
        gcongr
        rw [hL_eq, ← ENNReal.ofReal_mul hε_pos.le, ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [ε']
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < L + 1)]
        nlinarith [NNReal.coe_nonneg ε]

-- Wait: fix the final ε → 0 step in weighted_hausdorff_one_image_Icc_le above (use ε / (len + 1))!

private lemma weighted_hausdorff_one_image_Ioo_le {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Ioo a b)) (hinj : InjOn γ (Ioo a b))
    {W : ℂ → ℝ} (hW_cont : Continuous W) (hW_nn : ∀ z, 0 ≤ W z) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (W (γ t) * ‖γ' t‖) ≤
      ∫⁻ z in γ '' Ioo a b, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
  let c : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let d : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hc_lt_d : ∀ k, c k ≤ d k := by
    intro k
    dsimp only [c, d]
    have hpos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hle : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have hsub : ∀ k, Icc (c k) (d k) ⊆ Ioo a b := by
    intro k t ht
    have hpos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (by linarith) (by positivity)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmono : Monotone (fun k => Icc (c k) (d k)) := by
    intro k₁ k₂ hk t ht
    have hle : (b - a) / ((k₂ : ℝ) + 3) ≤ (b - a) / ((k₁ : ℝ) + 3) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 3)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hunion : Ioo a b = ⋃ k : ℕ, Icc (c k) (d k) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨hta, htb⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
      refine ⟨k, ?_, ?_⟩
      · have hpos : 0 < min (t - a) (b - t) := lt_min (by linarith) (by linarith)
        have h1 : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hpos).mp hk
          nlinarith [hpos]
        linarith [min_le_left (t - a) (b - t)]
      · have hpos : 0 < min (t - a) (b - t) := lt_min (by linarith) (by linarith)
        have h1 : (b - a) / ((k : ℝ) + 3) < min (t - a) (b - t) := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hpos).mp hk
          nlinarith [hpos]
        linarith [min_le_right (t - a) (b - t)]
    · rintro ⟨k, htk⟩
      exact hsub k htk
  have hcont_f : ContinuousOn (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖)) (Ioo a b) := by
    have hγ_cont : ContinuousOn γ (Ioo a b) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      ((hW_cont.comp_continuousOn hγ_cont).mul hγ'_cont.norm)
  have hmeas_ind : ∀ k : ℕ, Measurable ((Icc (c k) (d k)).indicator
      (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖))) := by
    intro k
    have hck : ContinuousOn (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖)) (Icc (c k) (d k)) :=
      hcont_f.mono (hsub k)
    classical
    refine measurable_of_isOpen fun U hU => ?_
    have hpre : (Icc (c k) (d k)).indicator (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖)) ⁻¹' U =
        (if (0 : ℝ≥0∞) ∈ U then (Icc (c k) (d k))ᶜ else ∅) ∪
        (Icc (c k) (d k) ∩ (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖)) ⁻¹' U) := by
      ext t
      by_cases ht : t ∈ Icc (c k) (d k)
      · simp [ht]
      · simp only [Set.mem_preimage, Set.indicator_of_notMem ht, Set.mem_union,
          Set.mem_inter_iff, ht, false_and, or_false]
        split_ifs with h0
        · exact ⟨fun _ => ht, fun _ => h0⟩
        · exact ⟨fun h => absurd h h0, False.elim⟩
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact measurableSet_Icc.compl
      · exact MeasurableSet.empty
    · obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hck U hU
      have hEq : Icc (c k) (d k) ∩ (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖)) ⁻¹' U =
          Icc (c k) (d k) ∩ V := by
        rw [Set.inter_comm, hV_eq, Set.inter_comm]
      rw [hEq]
      exact measurableSet_Icc.inter hV_open.measurableSet
  have hmono_ind : Monotone (fun k : ℕ => (Icc (c k) (d k)).indicator
      (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖))) := by
    intro k₁ k₂ hk t
    dsimp only
    by_cases ht1 : t ∈ Icc (c k₁) (d k₁)
    · rw [Set.indicator_of_mem ht1, Set.indicator_of_mem (hmono hk ht1)]
    · rw [Set.indicator_of_notMem ht1]; exact bot_le
  have hsup_eq : (Ioo a b).indicator (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖)) =
      fun t => ⨆ k : ℕ, (Icc (c k) (d k)).indicator (fun t => ENNReal.ofReal (W (γ t) * ‖γ' t‖)) t := by
    ext t
    by_cases ht : t ∈ Ioo a b
    · rw [Set.indicator_of_mem ht]
      rw [hunion, Set.mem_iUnion] at ht
      obtain ⟨k₀, hk₀⟩ := ht
      refine le_antisymm ?_ (iSup_le fun k => by
        by_cases hk : t ∈ Icc (c k) (d k)
        · rw [Set.indicator_of_mem hk]
        · rw [Set.indicator_of_notMem hk]; exact bot_le)
      exact le_iSup_of_le k₀ (by rw [Set.indicator_of_mem hk₀])
    · rw [Set.indicator_of_notMem ht]
      symm
      rw [ENNReal.iSup_eq_zero]
      intro k
      exact Set.indicator_of_notMem (fun hk => ht (hsub k hk)) _
  rw [← lintegral_indicator measurableSet_Ioo, hsup_eq, lintegral_iSup hmeas_ind hmono_ind]
  refine iSup_le fun k => ?_
  rw [lintegral_indicator measurableSet_Icc]
  calc ∫⁻ t in Icc (c k) (d k), ENNReal.ofReal (W (γ t) * ‖γ' t‖)
      ≤ ∫⁻ z in γ '' Icc (c k) (d k), ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) :=
        weighted_hausdorff_one_image_Icc_le (hc_lt_d k)
          (fun t ht => hγ t (hsub k ht)) (hγ'_cont.mono (hsub k)) (hinj.mono (hsub k))
          hW_cont hW_nn
    _ ≤ ∫⁻ z in γ '' Ioo a b, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) :=
        lintegral_mono_set (Set.image_mono (hsub k))


/- ### Exterior coeff k=1 Section 4: Weighted Crofton on level sets, reverse Fatou as r → 1⁺, and main theorem H2 -/

private noncomputable def weightedCount (P : ℂ[X]) (W : ℂ → ℝ) (R : ℝ) (θ h : ℝ) : ℝ≥0∞ :=
  ∑' x : {x : ℝ // ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = R},
    ENNReal.ofReal (W (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x.1 : ℂ) + (h : ℂ) * Complex.I)))

private lemma line_roots_finite_and_card_le {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) {R : ℝ} (hR : 0 < R) (θ h : ℝ) :
    ({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = R}).Finite ∧
    ({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = R}).ncard ≤ 2 * n := by
  let r : ℝ := R ^ ((1 : ℝ) / (n : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hR _
  have hrn : r ^ n = R := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one]
  let Qr : ℂ[X] := C ((r : ℂ) ^ n)⁻¹ * P.comp (C (r : ℂ) * X)
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hQr_m : Qr.Monic := by
    dsimp only [Qr]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_C_mul_X _ hrC_ne]; exact one_ne_zero),
      hPm.leadingCoeff, one_mul, Polynomial.leadingCoeff_C_mul_X, hPd,
      inv_mul_cancel₀ (pow_ne_zero n hrC_ne)]
  have hQr_d : Qr.natDegree = n := by
    dsimp only [Qr]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero n hrC_ne)),
      Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hrC_ne, mul_one, hPd]
  have h1 := lemniscate_line_roots_finite_and_card_le hn hQr_m hQr_d θ (h / r)
  have hset : {x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = R} =
      (fun y : ℝ => r * y) '' {y : ℝ | ‖Qr.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((y : ℂ) + ((h / r : ℝ) : ℂ) * Complex.I))‖ = 1} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨x / r, ?_, mul_div_cancel₀ x hr_pos.ne'⟩
      dsimp only [Qr]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, norm_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hrn]
      have harg : (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
          (((x / r : ℝ) : ℂ) + ((h / r : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) := by
        push_cast; field_simp [hrC_ne]
      rw [harg, hx, inv_mul_cancel₀ hR.ne']
    · rintro ⟨y, hy, rfl⟩
      dsimp only [Qr] at hy
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, norm_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hrn] at hy
      have harg : (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
          ((y : ℂ) + ((h / r : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((θ : ℂ) * Complex.I) * (((r * y : ℝ) : ℂ) + (h : ℂ) * Complex.I) := by
        push_cast; field_simp [hrC_ne]
      rw [harg] at hy
      rw [inv_mul_eq_div, div_eq_one_iff_eq hR.ne'] at hy
      exact hy
  rw [hset]
  refine ⟨h1.1.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (mul_right_injective₀ hr_pos.ne')]
  exact h1.2

private lemma level_set_eq_image_union_singleton {n : ℕ} (hn2 : 2 ≤ n) {q : ℂ[X]}
    (hqm : q.Monic) (hqd : q.natDegree = n) {r₀ r : ℝ} (hr₀ : 1 < r₀) (hr₀_lt_r : r₀ < r)
    {Φ : ℂ → ℂ} (hΦ_Q : ∀ w : ℂ, r₀ < ‖w‖ → q.eval (Φ w) = w ^ n)
    (hΦ_inj : InjOn Φ {w : ℂ | r₀ < ‖w‖}) :
    {z : ℂ | ‖q.eval z‖ = r ^ n} =
      ((fun t : ℝ => Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) '' Ioo (0 : ℝ) (2 * Real.pi)) ∪
        {Φ (r : ℂ)} := by
  have hr_pos : 0 < r := by linarith
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · intro hz
    have hqz_ne : q.eval z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact pow_pos hr_pos n)
    set u : ℂ := q.eval z / (r : ℂ) ^ n
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hz,
        div_self (pow_pos hr_pos n).ne']
    obtain ⟨α, _, hα_eq⟩ := exists_unitCirc_of_norm_eq_one hu_norm
    let wk : Fin n → ℂ := fun k =>
      (r : ℂ) * Complex.exp ((((α + 2 * Real.pi * (k.1 : ℝ)) / (n : ℝ)) : ℂ) * Complex.I)
    have hwk_norm : ∀ k : Fin n, ‖wk k‖ = r := fun k => by
      dsimp only [wk]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show (((α + 2 * Real.pi * (k.1 : ℝ)) / (n : ℝ)) : ℂ) =
          (((α + 2 * Real.pi * (k.1 : ℝ)) / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hwk_mem : ∀ k : Fin n, r₀ < ‖wk k‖ := fun k => by rw [hwk_norm k]; exact hr₀_lt_r
    have hwk_pow : ∀ k : Fin n, (wk k) ^ n = q.eval z := fun k => by
      dsimp only [wk]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp : (n : ℂ) * ((((α + 2 * Real.pi * (k.1 : ℝ)) / (n : ℝ)) : ℂ) * Complex.I) =
          (α : ℂ) * Complex.I + (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hnC]
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
      have h1 : Complex.exp ((α : ℂ) * Complex.I) = q.eval z / (r : ℂ) ^ n := hα_eq
      rw [h1, mul_div_cancel₀ _ (pow_ne_zero n hrC_ne)]
    have hwk_inj : Function.Injective wk := by
      intro k₁ k₂ heq
      have hexp_eq : Complex.exp ((((α + 2 * Real.pi * (k₁.1 : ℝ)) / (n : ℝ)) : ℂ) * Complex.I) =
          Complex.exp ((((α + 2 * Real.pi * (k₂.1 : ℝ)) / (n : ℝ)) : ℂ) * Complex.I) :=
        mul_left_cancel₀ hrC_ne heq
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
      obtain ⟨m, hm⟩ := hexp_eq
      have h1 : ((((α + 2 * Real.pi * (k₁.1 : ℝ)) / (n : ℝ) -
          (α + 2 * Real.pi * (k₂.1 : ℝ)) / (n : ℝ) - (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) *
          Complex.I = 0 := by
        push_cast; linear_combination hm
      have h2 := congrArg Complex.re ((mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero)
      simp only [Complex.ofReal_re, Complex.zero_re] at h2
      have hdiff : ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ) = (m : ℝ) := by
        have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h3 : (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ) - (m : ℝ)) = 0 := by
          have : (2 * Real.pi) * (((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ) - (m : ℝ)) =
              (α + 2 * Real.pi * (k₁.1 : ℝ)) / (n : ℝ) -
              (α + 2 * Real.pi * (k₂.1 : ℝ)) / (n : ℝ) - (m : ℝ) * (2 * Real.pi) := by
            field_simp [hnR]; ring
          linarith
        linarith [(mul_eq_zero.mp h3).resolve_left hpi_ne]
      have hm0 : m = 0 := by
        by_contra hne
        have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hk_lt : |(k₁.1 : ℝ) - (k₂.1 : ℝ)| < (n : ℝ) := by
          rw [abs_lt]
          have h1k : (k₁.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k₁.2
          have h2k : (k₂.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k₂.2
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k₁.1, Nat.cast_nonneg (α := ℝ) k₂.1]
        have hdiv_lt : |((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (n : ℝ)| < 1 := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_pos hn_pos, div_lt_one hn_pos]
          exact hk_lt
        rw [hdiff] at hdiv_lt
        linarith
      rw [hm0, Int.cast_zero, div_eq_zero_iff] at hdiff
      have hkeq : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by
        rcases hdiff with h0 | hn0'
        · linarith
        · exact absurd hn0' (Nat.cast_ne_zero.mpr (by omega))
      exact Fin.ext (Nat.cast_injective hkeq)
    have hΦwk_inj : Function.Injective (fun k : Fin n => Φ (wk k)) := fun k₁ k₂ heq =>
      hwk_inj (hΦ_inj (hwk_mem k₁) (hwk_mem k₂) heq)
    let Pz : ℂ[X] := q - C (q.eval z)
    have hPz_ne : Pz ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have hPz_deg : Pz.natDegree = n := by
        dsimp only [Pz]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_C, hqd]; omega), hqd]
      rw [hPz_deg, Polynomial.natDegree_zero] at hdeg
      omega
    have hPz_deg : Pz.natDegree = n := by
      dsimp only [Pz]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_C, hqd]; omega), hqd]
    let S : Finset ℂ := Finset.univ.image (fun k : Fin n => Φ (wk k))
    have hS_card : S.card = n := by
      rw [Finset.card_image_of_injective _ hΦwk_inj, Finset.card_fin]
    have hS_sub : S ⊆ Pz.roots.toFinset := by
      intro w hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPz_ne, Polynomial.IsRoot.def]
      simp only [Pz, Polynomial.eval_sub, Polynomial.eval_C, hΦ_Q (wk k) (hwk_mem k), hwk_pow k,
        sub_self]
    have hroots_card : Pz.roots.toFinset.card ≤ n := by
      calc Pz.roots.toFinset.card ≤ Pz.roots.card := Multiset.toFinset_card_le _
        _ ≤ Pz.natDegree := Polynomial.card_roots' Pz
        _ = n := hPz_deg
    have hS_eq : S = Pz.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by linarith)
    have hz_mem : z ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hPz_ne, Polynomial.IsRoot.def]
      simp [Pz]
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hz_mem
    have hu_k : ‖wk k / (r : ℂ)‖ = 1 := by
      rw [norm_div, hwk_norm k, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_self hr_pos.ne']
    obtain ⟨t, ht_mem, ht_eq⟩ := exists_unitCirc_of_norm_eq_one hu_k
    have hwk_eq : wk k = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      have h1 : Complex.exp ((t : ℂ) * Complex.I) = wk k / (r : ℂ) := ht_eq
      rw [h1, mul_div_cancel₀ _ hrC_ne]
    rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
    · right
      rw [← hk_eq, hwk_eq]
      simp
    · left
      exact ⟨t, ⟨ht_pos, ht_mem.2⟩, by rw [← hk_eq, hwk_eq]⟩
  · rintro (⟨t, _, rfl⟩ | rfl)
    · have hmem : r₀ < ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₀_lt_r
      rw [hΦ_Q _ hmem, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · have hmem : r₀ < ‖(r : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr₀_lt_r
      rw [hΦ_Q _ hmem, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]

private lemma weighted_crofton_gt_one_eq {n : ℕ} (hn2 : 2 ≤ n) {q : ℂ[X]}
    (hqm : q.Monic) (hqd : q.natDegree = n) {r₀ r : ℝ} (hr₀ : 1 < r₀) (hr₀_lt_r : r₀ < r)
    {Φ : ℂ → ℂ} (hΦ_diff : DifferentiableOn ℂ Φ {w : ℂ | r₀ < ‖w‖})
    (hΦ_Q : ∀ w : ℂ, r₀ < ‖w‖ → q.eval (Φ w) = w ^ n)
    (hΦ_inj : InjOn Φ {w : ℂ | r₀ < ‖w‖})
    {W : ℂ → ℝ} (hW_cont : Continuous W) (hW_nn : ∀ z, 0 ≤ W z) :
    let γ : ℝ → ℂ := fun t => Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    (∀ θ : ℝ, AEMeasurable (fun h : ℝ => weightedCount q W (r ^ n) θ h) volume) ∧
    AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, weightedCount q W (r ^ n) θ h)
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
    ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount q W (r ^ n) θ h =
      2 * ∫⁻ t in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (W (γ t) * ‖deriv γ t‖) := by
  intro γ
  have hr_pos : 0 < r := by linarith
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let U : Set ℂ := {w : ℂ | r₀ < ‖w‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hcm_mem : ∀ t : ℝ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ U := fun t => by
    show r₀ < ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₀_lt_r
  let γ' : ℝ → ℂ := fun t => deriv Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
    ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
  have hγ_strict : ∀ t : ℝ, HasStrictDerivAt γ (γ' t) t := by
    intro t
    have hΦ_at : HasStrictDerivAt Φ (deriv Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
      (hΦ_diff.analyticAt (hU_open.mem_nhds (hcm_mem t))).hasStrictDerivAt
    have h1 : HasStrictDerivAt (fun s : ℝ => (r : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
        ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have hexp : HasStrictDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
        have hlin : HasStrictDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasStrictFDerivAt (x := t)).hasStrictDerivAt.mul_const Complex.I
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using
          (Complex.hasStrictDerivAt_exp ((t : ℂ) * Complex.I)).scomp t hlin
      simpa [mul_assoc] using hexp.const_mul (r : ℂ)
    have hcomp := hΦ_at.scomp t h1
    change HasStrictDerivAt γ
      (((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I) •
        deriv Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) t at hcomp
    convert hcomp using 1
    dsimp only [γ']; rw [smul_eq_mul]; ring
  have hγ'_eq : ∀ t : ℝ, deriv γ t = γ' t := fun t => (hγ_strict t).hasDerivAt.deriv
  have hγ_cont : ContinuousOn γ (Ioo (0 : ℝ) (2 * Real.pi)) :=
    (hΦ_diff.continuousOn.comp_continuous (by fun_prop) hcm_mem).continuousOn
  have hγ'_cont : ContinuousOn γ' (Ioo (0 : ℝ) (2 * Real.pi)) :=
    (((hΦ_diff.deriv hU_open).continuousOn.comp_continuous (by fun_prop) hcm_mem).mul
      (by fun_prop)).continuousOn
  have hγ_inj : InjOn γ (Ioo (0 : ℝ) (2 * Real.pi)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have harg := hΦ_inj (hcm_mem t₁) (hcm_mem t₂) heq
    have hexp := mul_left_cancel₀ hrC_ne harg
    exact unitCirc_injOn_Ioo ht₁ ht₂ hexp
  have hlevel := level_set_eq_image_union_singleton hn2 hqm hqd hr₀ hr₀_lt_r hΦ_Q hΦ_inj
  have hae_eq : ∀ θ : ℝ,
      (fun h : ℝ => weightedCount q W (r ^ n) θ h) =ᵐ[volume]
      (fun h : ℝ => ∑' t : {t : ℝ // t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h}, ENNReal.ofReal (W (γ t.1))) := by
    intro θ
    let h₀ : ℝ := (Complex.exp (-(θ : ℂ) * Complex.I) * Φ (r : ℂ)).im
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := h₀))] with h hh
    have hh_ne : h ≠ h₀ := hh
    let e : {t : ℝ // t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h} ≃
        {x : ℝ // ‖q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = r ^ n} :=
      { toFun := fun t =>
          ⟨(Complex.exp (-(θ : ℂ) * Complex.I) * γ t.1).re, by
            have hrot : Complex.exp ((θ : ℂ) * Complex.I) *
                (((Complex.exp (-(θ : ℂ) * Complex.I) * γ t.1).re : ℂ) + (h : ℂ) * Complex.I) =
                γ t.1 := by
              set z₀ : ℂ := γ t.1
              have hz₀ : (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).im = h := t.2.2
              rw [← hz₀, Complex.re_add_im, ← mul_assoc, ← Complex.exp_add]
              have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]
            rw [hrot]
            have hmem : γ t.1 ∈ {z : ℂ | ‖q.eval z‖ = r ^ n} := by
              rw [hlevel]; exact Or.inl ⟨t.1, t.2.1, rfl⟩
            exact hmem⟩
        invFun := fun x => by
          have hmem : Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I) ∈
              {z : ℂ | ‖q.eval z‖ = r ^ n} := x.2
          rw [hlevel] at hmem
          have hnot_sing : Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I) ≠
              Φ (r : ℂ) := by
            intro heq
            apply hh_ne
            dsimp only [h₀]
            rw [← heq, ← mul_assoc, ← Complex.exp_add]
            have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]
            simp
          have himg : Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I) ∈
              γ '' Ioo (0 : ℝ) (2 * Real.pi) :=
            hmem.resolve_right hnot_sing
          refine ⟨Classical.choose himg, (Classical.choose_spec himg).1, ?_⟩
          rw [(Classical.choose_spec himg).2, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
        left_inv := fun t => by
          apply Subtype.ext
          have hrot : Complex.exp ((θ : ℂ) * Complex.I) *
              (((Complex.exp (-(θ : ℂ) * Complex.I) * γ t.1).re : ℂ) + (h : ℂ) * Complex.I) =
              γ t.1 := by
            set z₀ : ℂ := γ t.1
            have hz₀ : (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).im = h := t.2.2
            rw [← hz₀, Complex.re_add_im, ← mul_assoc, ← Complex.exp_add]
            have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]
          have hspec := Classical.choose_spec (show Complex.exp ((θ : ℂ) * Complex.I) *
              (((Complex.exp (-(θ : ℂ) * Complex.I) * γ t.1).re : ℂ) + (h : ℂ) * Complex.I) ∈
              γ '' Ioo (0 : ℝ) (2 * Real.pi) from ⟨t.1, t.2.1, hrot.symm⟩)
          exact hγ_inj hspec.1 t.2.1 (hspec.2.trans hrot)
        right_inv := fun x => by
          apply Subtype.ext
          have hmem : Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I) ∈
              γ '' Ioo (0 : ℝ) (2 * Real.pi) := by
            have hm : Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I) ∈
                {z : ℂ | ‖q.eval z‖ = r ^ n} := x.2
            rw [hlevel] at hm
            refine hm.resolve_right fun heq => hh_ne ?_
            dsimp only [h₀]
            rw [← heq, ← mul_assoc, ← Complex.exp_add]
            have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]; simp
          have hspec := (Classical.choose_spec hmem).2
          dsimp only
          rw [hspec, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]; simp }
    dsimp only [weightedCount]
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun t => ?_
    have hrot : Complex.exp ((θ : ℂ) * Complex.I) *
        (((Complex.exp (-(θ : ℂ) * Complex.I) * γ t.1).re : ℂ) + (h : ℂ) * Complex.I) =
        γ t.1 := by
      set z₀ : ℂ := γ t.1
      have hz₀ : (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).im = h := t.2.2
      rw [← hz₀, Complex.re_add_im, ← mul_assoc, ← Complex.exp_add]
      have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
    simp only [e, Equiv.coe_fn_mk, hrot]
  have hcr := weighted_crofton_1d_curve measurableSet_Ioo (fun t _ => hγ_strict t) hγ_cont hγ'_cont
    hW_cont hW_nn
  refine ⟨fun θ => (weighted_lintegral_curve_proj measurableSet_Ioo (fun t _ => hγ_strict t)
      hW_cont hγ_cont θ).1.congr (hae_eq θ).symm, ?_, ?_⟩
  · have heq_fn : (fun θ : ℝ => ∫⁻ h : ℝ, weightedCount q W (r ^ n) θ h) =
        fun θ : ℝ => ∫⁻ h : ℝ, ∑' t : {t : ℝ // t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h}, ENNReal.ofReal (W (γ t.1)) :=
      funext fun θ => lintegral_congr_ae (hae_eq θ)
    rw [heq_fn]
    exact hcr.1
  · have heq_fn : ∀ θ : ℝ, ∫⁻ h : ℝ, weightedCount q W (r ^ n) θ h =
        ∫⁻ h : ℝ, ∑' t : {t : ℝ // t ∈ Ioo (0 : ℝ) (2 * Real.pi) ∧
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ t).im = h}, ENNReal.ofReal (W (γ t.1)) :=
      fun θ => lintegral_congr_ae (hae_eq θ)
    simp_rw [heq_fn, hγ'_eq]
    exact hcr.2


private lemma limsup_weightedCount_le_at_regular_line {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hqm : q.Monic) (hqd : q.natDegree = n) {W : ℂ → ℝ} (hW_cont : Continuous W)
    (hW_nn : ∀ z, 0 ≤ W z) {R₀ : ℝ}
    (hR₀ : ∀ r ∈ Icc (1 : ℝ) 2, ∀ z : ℂ, ‖q.eval z‖ = r ^ n → ‖z‖ ≤ R₀)
    (θ h : ℝ) {rseq : ℕ → ℝ} (hr_tend : Tendsto rseq atTop (nhds 1))
    (hr_mem : ∀ k, rseq k ∈ Icc (1 : ℝ) 2)
    (hreg : ∀ x : ℝ,
      ‖q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0) :
    Filter.limsup (fun k => weightedCount q W (rseq k ^ n) θ h) atTop ≤
      weightedCount q W 1 θ h := by
  classical
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let z : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * Complex.I)
  let S₁ : Set ℝ := {x : ℝ | ‖q.eval (z x)‖ = 1}
  have hS₁_fin : S₁.Finite := (lemniscate_line_roots_finite_and_card_le hn hqm hqd θ h).1
  have hS₁_card : S₁.ncard ≤ 2 * n := (lemniscate_line_roots_finite_and_card_le hn hqm hqd θ h).2
  have hz_cont : Continuous z := by
    dsimp only [z]
    exact continuous_const.mul ((Complex.continuous_ofReal.add continuous_const))
  let G : ℝ → ℝ := fun x => Complex.normSq (q.eval (z x))
  let G' : ℝ → ℝ := fun x =>
    2 * (starRingEnd ℂ (q.eval (z x)) * q.derivative.eval (z x) * u).re
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (G' x) x := by
    intro x
    have hz_d : HasDerivAt z u x := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
      simpa using h1.const_mul u
    have hqz_d : HasDerivAt (fun t : ℝ => q.eval (z t)) (q.derivative.eval (z x) * u) x := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using (q.hasDerivAt (z x)).scomp x hz_d
    have hre : HasDerivAt (fun t : ℝ => (q.eval (z t)).re) ((q.derivative.eval (z x) * u).re) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hqz_d
    have him : HasDerivAt (fun t : ℝ => (q.eval (z t)).im) ((q.derivative.eval (z x) * u).im) x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hqz_d
    have hns : HasDerivAt (fun t : ℝ => (q.eval (z t)).re * (q.eval (z t)).re +
          (q.eval (z t)).im * (q.eval (z t)).im)
        (((q.derivative.eval (z x) * u).re * (q.eval (z x)).re +
          (q.eval (z x)).re * (q.derivative.eval (z x) * u).re) +
         ((q.derivative.eval (z x) * u).im * (q.eval (z x)).im +
          (q.eval (z x)).im * (q.derivative.eval (z x) * u).im)) x :=
      (hre.mul hre).add (him.mul him)
    convert hns using 1
    · ext t; simp [G, Complex.normSq_apply]
    · dsimp only [G']
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_assoc]
      ring
  have hG_cont : Continuous G := Complex.continuous_normSq.comp (q.continuous.comp hz_cont)
  have hG'_cont : Continuous G' := by
    have h1 : Continuous (fun x => starRingEnd ℂ (q.eval (z x))) :=
      Complex.continuous_conj.comp (q.continuous.comp hz_cont)
    have h2 : Continuous (fun x => q.derivative.eval (z x)) :=
      q.derivative.continuous.comp hz_cont
    exact continuous_const.mul (Complex.continuous_re.comp ((h1.mul h2).mul continuous_const))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let ε' : ℝ := (ε : ℝ) / (2 * (n : ℝ) + 1)
  have hε'_pos : 0 < ε' := div_pos (NNReal.coe_pos.mpr hε) (by positivity)
  -- For each a ∈ S₁, choose δ a > 0 so that on (a - δ a, a + δ a), G' ≠ 0 and W (z x) ≤ W (z a) + ε'
  have hδ_ex : ∀ a : ℝ, ∃ δ > 0, a ∈ S₁ →
      (∀ x : ℝ, |x - a| < δ → G' x ≠ 0 ∧ W (z x) ≤ W (z a) + ε') := by
    intro a
    by_cases ha : a ∈ S₁
    · have hG'a : G' a ≠ 0 := mul_ne_zero two_ne_zero (hreg a ha)
      have hopen1 : IsOpen {x : ℝ | G' x ≠ 0} := isOpen_ne.preimage hG'_cont
      have hopen2 : IsOpen {x : ℝ | W (z x) < W (z a) + ε'} :=
        isOpen_lt (hW_cont.comp hz_cont) continuous_const
      have hmem : a ∈ {x : ℝ | G' x ≠ 0} ∩ {x : ℝ | W (z x) < W (z a) + ε'} :=
        ⟨hG'a, show W (z a) < W (z a) + ε' by linarith⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hopen1.inter hopen2) a hmem
      refine ⟨δ, hδ_pos, fun _ x hx => ?_⟩
      have hx' := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
      exact ⟨hx'.1, hx'.2.le⟩
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ hδ_pos hδ_prop using hδ_ex
  let U : Set ℝ := ⋃ a ∈ hS₁_fin.toFinset, Ioo (a - δ a) (a + δ a)
  have hU_open : IsOpen U := isOpen_biUnion fun a _ => isOpen_Ioo
  let K : Set ℝ := Icc (-R₀) R₀ \ U
  have hK_comp : IsCompact K := isCompact_Icc.diff hU_open
  -- Eventually G x ≠ rseq k ^ (2 * n) on K
  have hK_ev : ∀ᶠ k in atTop, ∀ x ∈ K, G x ≠ rseq k ^ (2 * n) := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∀ m : ℕ, ∃ k ≥ m, ∃ x ∈ K, G x = rseq k ^ (2 * n) := by
      intro m
      obtain ⟨k, hk, hx⟩ := Filter.frequently_atTop.mp hnot m
      push Not at hx
      exact ⟨k, hk, hx⟩
    choose kseq hk_ge xseq hx_mem hx_eq using hfreq
    have hrk_tend : Tendsto (fun m => rseq (kseq m)) atTop (nhds 1) :=
      hr_tend.comp (tendsto_atTop_mono hk_ge tendsto_id)
    obtain ⟨x₀, hx₀_K, φ, hφ_mono, hxφ_tend⟩ := hK_comp.tendsto_subseq hx_mem
    have hG_tend : Tendsto (fun j => G (xseq (φ j))) atTop (nhds (G x₀)) :=
      (hG_cont.tendsto x₀).comp hxφ_tend
    have hr_pow_tend : Tendsto (fun j => rseq (kseq (φ j)) ^ (2 * n)) atTop (nhds (1 ^ (2 * n))) :=
      (hrk_tend.comp hφ_mono.tendsto_atTop).pow (2 * n)
    have hG_eq_1 : G x₀ = 1 := by
      have heq_fn : (fun j => G (xseq (φ j))) = (fun j => rseq (kseq (φ j)) ^ (2 * n)) :=
        funext fun j => hx_eq (φ j)
      rw [heq_fn] at hG_tend
      simpa using tendsto_nhds_unique hG_tend hr_pow_tend
    have hx₀_S₁ : x₀ ∈ S₁ := by
      show ‖q.eval (z x₀)‖ = 1
      have hsq : ‖q.eval (z x₀)‖ ^ 2 = 1 := by rwa [← Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (q.eval (z x₀))]
    have hx₀_U : x₀ ∈ U := by
      refine mem_biUnion (hS₁_fin.mem_toFinset.mpr hx₀_S₁) ?_
      exact ⟨by linarith [hδ_pos x₀], by linarith [hδ_pos x₀]⟩
    exact hx₀_K.2 hx₀_U
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hK_ev] with k hKk
  have hrk_pos : 0 < rseq k := by linarith [(hr_mem k).1]
  let Sk : Set ℝ := {x : ℝ | ‖q.eval (z x)‖ = rseq k ^ n}
  have hSk_fin : Sk.Finite :=
    (line_roots_finite_and_card_le hn hqm hqd (pow_pos hrk_pos n) θ h).1
  -- Every x ∈ Sk lies in Ioo (a - δ a) (a + δ a) for some a ∈ hS₁_fin.toFinset
  have hSk_sub_U : Sk ⊆ U := by
    intro x hx
    have hx_norm : ‖z x‖ ≤ R₀ := hR₀ (rseq k) (hr_mem k) (z x) hx
    have hx_abs : |x| ≤ R₀ := by
      have h1 : ‖z x‖ = ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
        dsimp only [z, u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have h2 : |x| ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_re_le_norm ((x : ℂ) + (h : ℂ) * Complex.I)
      linarith
    have hx_Icc : x ∈ Icc (-R₀) R₀ := abs_le.mp hx_abs
    by_contra hx_not_U
    have hx_K : x ∈ K := ⟨hx_Icc, hx_not_U⟩
    have hGx : G x = rseq k ^ (2 * n) := by
      dsimp only [G]; rw [Complex.normSq_eq_norm_sq, hx, ← pow_mul, mul_comm n 2]
    exact hKk x hx_K hGx
  -- On each interval Ioo (a - δ a) (a + δ a), Sk has at most one point (by Rolle's theorem)
  have hSk_subsing : ∀ a ∈ hS₁_fin.toFinset,
      (Sk ∩ Ioo (a - δ a) (a + δ a)).Subsingleton := by
    intro a ha x₁ hx₁ x₂ hx₂
    by_contra hne
    have ha_S₁ : a ∈ S₁ := hS₁_fin.mem_toFinset.mp ha
    have hGx1 : G x₁ = rseq k ^ (2 * n) := by
      dsimp only [G]; rw [Complex.normSq_eq_norm_sq, hx₁.1, ← pow_mul, mul_comm n 2]
    have hGx2 : G x₂ = rseq k ^ (2 * n) := by
      dsimp only [G]; rw [Complex.normSq_eq_norm_sq, hx₂.1, ← pow_mul, mul_comm n 2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hG'c⟩ := exists_hasDerivAt_eq_zero hlt
        hG_cont.continuousOn (hGx1.trans hGx2.symm) (fun t _ => hG_deriv t)
      have hc_abs : |c - a| < δ a := by
        rw [abs_lt]; constructor <;> linarith [hc.1, hc.2, hx₁.2.1, hx₂.2.2]
      exact (hδ_prop a ha_S₁ c hc_abs).1 hG'c
    · obtain ⟨c, hc, hG'c⟩ := exists_hasDerivAt_eq_zero hgt
        hG_cont.continuousOn (hGx2.trans hGx1.symm) (fun t _ => hG_deriv t)
      have hc_abs : |c - a| < δ a := by
        rw [abs_lt]; constructor <;> linarith [hc.1, hc.2, hx₂.2.1, hx₁.2.2]
      exact (hδ_prop a ha_S₁ c hc_abs).1 hG'c
  -- Map each x ∈ hSk_fin.toFinset to an a ∈ hS₁_fin.toFinset with x ∈ Ioo (a - δ a) (a + δ a)
  have hchoose : ∀ x ∈ hSk_fin.toFinset, ∃ a ∈ hS₁_fin.toFinset, x ∈ Ioo (a - δ a) (a + δ a) := by
    intro x hx
    have hxU : x ∈ U := hSk_sub_U (hSk_fin.mem_toFinset.mp hx)
    simpa only [U, Set.mem_iUnion, exists_prop] using hxU
  let φ : ℝ → ℝ := fun x => if hx : x ∈ hSk_fin.toFinset then Classical.choose (hchoose x hx) else 0
  have hφ_mem : ∀ x ∈ hSk_fin.toFinset, φ x ∈ hS₁_fin.toFinset := fun x hx => by
    simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hchoose x hx)).1
  have hφ_Ioo : ∀ x ∈ hSk_fin.toFinset, x ∈ Ioo (φ x - δ (φ x)) (φ x + δ (φ x)) := fun x hx => by
    simp only [φ, dif_pos hx]; exact (Classical.choose_spec (hchoose x hx)).2
  have hφ_inj : Set.InjOn φ hSk_fin.toFinset := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁ ∈ Sk ∩ Ioo (φ x₁ - δ (φ x₁)) (φ x₁ + δ (φ x₁)) :=
      ⟨hSk_fin.mem_toFinset.mp hx₁, hφ_Ioo x₁ hx₁⟩
    have h2 : x₂ ∈ Sk ∩ Ioo (φ x₁ - δ (φ x₁)) (φ x₁ + δ (φ x₁)) :=
      ⟨hSk_fin.mem_toFinset.mp hx₂, heq ▸ hφ_Ioo x₂ hx₂⟩
    exact hSk_subsing (φ x₁) (hφ_mem x₁ hx₁) h1 h2
  -- Rewrite both weightedCounts as Finset sums
  have hwc_k : weightedCount q W (rseq k ^ n) θ h =
      ∑ x ∈ hSk_fin.toFinset, ENNReal.ofReal (W (z x)) := by
    dsimp only [weightedCount]
    rw [tsum_eq_sum (s := hSk_fin.toFinset.attach.map
      ⟨fun x => ⟨x.1, hSk_fin.mem_toFinset.mp x.2⟩,
        fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩)]
    · rw [Finset.sum_map]
      change (∑ x ∈ hSk_fin.toFinset.attach, ENNReal.ofReal (W (z x.1))) = _
      exact Finset.sum_attach hSk_fin.toFinset (fun x => ENNReal.ofReal (W (z x)))
    · intro x hx
      exfalso; apply hx
      rw [Finset.mem_map]
      exact ⟨⟨x.1, hSk_fin.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, rfl⟩
  have hwc_1 : weightedCount q W 1 θ h =
      ∑ a ∈ hS₁_fin.toFinset, ENNReal.ofReal (W (z a)) := by
    dsimp only [weightedCount]
    rw [tsum_eq_sum (s := hS₁_fin.toFinset.attach.map
      ⟨fun a => ⟨a.1, hS₁_fin.mem_toFinset.mp a.2⟩,
        fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩)]
    · rw [Finset.sum_map]
      change (∑ a ∈ hS₁_fin.toFinset.attach, ENNReal.ofReal (W (z a.1))) = _
      exact Finset.sum_attach hS₁_fin.toFinset (fun a => ENNReal.ofReal (W (z a)))
    · intro a ha
      exfalso; apply ha
      rw [Finset.mem_map]
      exact ⟨⟨a.1, hS₁_fin.mem_toFinset.mpr a.2⟩, Finset.mem_attach _ _, rfl⟩
  rw [hwc_k, hwc_1]
  calc ∑ x ∈ hSk_fin.toFinset, ENNReal.ofReal (W (z x))
      ≤ ∑ x ∈ hSk_fin.toFinset, ENNReal.ofReal (W (z (φ x)) + ε') := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hIoo := hφ_Ioo x hx
        have habs : |x - φ x| < δ (φ x) := by
          rw [abs_lt]; constructor <;> linarith [hIoo.1, hIoo.2]
        exact ENNReal.ofReal_le_ofReal
          ((hδ_prop (φ x) (hS₁_fin.mem_toFinset.mp (hφ_mem x hx)) x habs).2)
    _ ≤ ∑ a ∈ hS₁_fin.toFinset, ENNReal.ofReal (W (z a) + ε') := by
        rw [← Finset.sum_image (f := fun a => ENNReal.ofReal (W (z a) + ε')) hφ_inj]
        exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hφ_mem)
    _ = (∑ a ∈ hS₁_fin.toFinset, ENNReal.ofReal (W (z a))) +
          ∑ _a ∈ hS₁_fin.toFinset, ENNReal.ofReal ε' := by
        simp_rw [ENNReal.ofReal_add (hW_nn _) hε'_pos.le, Finset.sum_add_distrib]
    _ ≤ (∑ a ∈ hS₁_fin.toFinset, ENNReal.ofReal (W (z a))) + (ε : ℝ≥0∞) := by
        gcongr
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_coe_nnreal]
        apply ENNReal.ofReal_le_ofReal
        have hcard_le : (hS₁_fin.toFinset.card : ℝ) ≤ 2 * (n : ℝ) := by
          have h1 : hS₁_fin.toFinset.card = S₁.ncard := (Set.ncard_eq_toFinset_card S₁ hS₁_fin).symm
          exact_mod_cast h1.le.trans hS₁_card
        dsimp only [ε']
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1)]
        nlinarith [NNReal.coe_nonneg ε]

private lemma weighted_crofton_eq_one_le {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n)
    {W : ℂ → ℝ} (hW_cont : Continuous W) (hW_nn : ∀ z, 0 ≤ W z) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount P W 1 θ h) ≤
      2 * ∫⁻ z in {z : ℂ | ‖P.eval z‖ = 1}, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) ∧
    (μH[1] : Measure ℂ) {z : ℂ | ‖P.eval z‖ = 1} < ⊤ ∧
    (∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume, ∀ x : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0) := by
  have hP'_ne : P.derivative ≠ 0 := poly_derivative_ne_zero hn hPm hPd
  -- Finite set of critical angles in (0, 2*pi)
  let CritAngles : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) (2 * Real.pi) | ∃ c ∈ P.derivative.roots.toFinset, P.eval c = unitCirc t}
  have hCrit_fin : CritAngles.Finite := by
    have himg_sub : unitCirc '' CritAngles ⊆ P.eval '' (P.derivative.roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, ⟨_, c, hc, hce⟩, rfl⟩
      exact ⟨c, Finset.mem_coe.mpr hc, hce⟩
    have himg_fin : (unitCirc '' CritAngles).Finite :=
      ((Finset.finite_toSet _).image P.eval).subset himg_sub
    exact himg_fin.of_finite_image (unitCirc_injOn_Ioo.mono fun _ ht => ht.1)
  classical
  let pts : Finset ℝ := insert (0 : ℝ) (insert (2 * Real.pi) hCrit_fin.toFinset)
  have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_insert_self _ _
  have h2pi_mem : 2 * Real.pi ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpts_card : 2 ≤ pts.card := by
    have hsub : ({0, 2 * Real.pi} : Finset ℝ) ⊆ pts := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_mem
      · exact h2pi_mem
    have hpair : ({0, 2 * Real.pi} : Finset ℝ).card = 2 :=
      Finset.card_pair (by linarith [Real.pi_pos])
    linarith [Finset.card_le_card hsub]
  let m : ℕ := pts.card - 1
  have hm_eq : pts.card = m + 1 := by omega
  let a : Fin (m + 1) ↪o ℝ := pts.orderEmbOfFin hm_eq
  have ha_mem : ∀ k : Fin (m + 1), a k ∈ pts := fun k => Finset.orderEmbOfFin_mem pts hm_eq k
  have ha_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ 2 * Real.pi := by
    intro x hx
    simp only [pts, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩
    · exact ⟨le_of_lt hx.1.1, le_of_lt hx.1.2⟩
  have ha_range : Set.range a = (pts : Set ℝ) := Finset.range_orderEmbOfFin pts hm_eq
  have ha_zero : a ⟨0, by omega⟩ = 0 := by
    have hge : 0 ≤ a ⟨0, by omega⟩ := (ha_bounds _ (ha_mem _)).1
    have hmem : (0 : ℝ) ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h0_mem
    obtain ⟨k, hk⟩ := hmem
    have hle : a ⟨0, by omega⟩ ≤ a k := a.monotone (Fin.zero_le k)
    linarith
  have ha_last : a ⟨m, by omega⟩ = 2 * Real.pi := by
    have hle : a ⟨m, by omega⟩ ≤ 2 * Real.pi := (ha_bounds _ (ha_mem _)).2
    have hmem : 2 * Real.pi ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr h2pi_mem
    obtain ⟨k, hk⟩ := hmem
    have hge : a k ≤ a ⟨m, by omega⟩ := a.monotone (by exact Nat.le_of_lt_succ k.2)
    linarith
  let lo : Fin m → ℝ := fun i => a ⟨i.1, by omega⟩
  let hi : Fin m → ℝ := fun i => a ⟨i.1 + 1, by omega⟩
  have hlo_lt_hi : ∀ i : Fin m, lo i < hi i := fun i =>
    a.strictMono (show (⟨i.1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self _)
  have hIoo_sub : ∀ i : Fin m, Ioo (lo i) (hi i) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
    intro i t ht
    have h1 : 0 ≤ lo i := by
      rw [← ha_zero]; exact a.monotone (Nat.zero_le i.1)
    have h2 : hi i ≤ 2 * Real.pi := by
      rw [← ha_last]; exact a.monotone (by exact i.2)
    exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
  have hIoo_disj_pts : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i), t ∉ pts := by
    intro i t ht hmem
    have hmem' : t ∈ Set.range a := by rw [ha_range]; exact Finset.mem_coe.mpr hmem
    obtain ⟨k, rfl⟩ := hmem'
    have h1 : (⟨i.1, by omega⟩ : Fin (m + 1)) < k := a.lt_iff_lt.mp ht.1
    have h2 : k < (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) := a.lt_iff_lt.mp ht.2
    have h1' : i.1 < k.1 := h1
    have h2' : k.1 < i.1 + 1 := h2
    omega
  have hIoo_reg : ∀ i : Fin m, ∀ t ∈ Ioo (lo i) (hi i),
      ∀ z : ℂ, P.eval z = unitCirc t → P.derivative.eval z ≠ 0 := by
    intro i t ht z hz hdz
    have hz_root : z ∈ P.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_ne, Polynomial.IsRoot.def]
      exact hdz
    have ht_crit : t ∈ CritAngles := ⟨hIoo_sub i ht, z, hz_root, hz⟩
    have ht_pts : t ∈ pts :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hCrit_fin.mem_toFinset.mpr ht_crit))
    exact hIoo_disj_pts i t ht ht_pts
  have hIoo_pair_disj : Pairwise fun i₁ i₂ : Fin m =>
      Disjoint (Ioo (lo i₁) (hi i₁)) (Ioo (lo i₂) (hi i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : hi i₁ ≤ lo i₂ := a.monotone (show (i₁.1 + 1 : ℕ) ≤ i₂.1 by omega)
      linarith [ht₁.2, ht₂.1]
    · have hle : hi i₂ ≤ lo i₁ := a.monotone (show (i₂.1 + 1 : ℕ) ≤ i₁.1 by omega)
      linarith [ht₂.2, ht₁.1]
  have hcover_Ico : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi), t ∉ pts →
      ∃ i : Fin m, t ∈ Ioo (lo i) (hi i) := by
    intro t ht hnot
    let S_lt : Finset (Fin (m + 1)) := Finset.univ.filter fun k => a k < t
    have h0_lt : (⟨0, by omega⟩ : Fin (m + 1)) ∈ S_lt := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ha_zero]
      exact lt_of_le_of_ne ht.1 (fun h => hnot (h ▸ h0_mem))
    let kmax := S_lt.max' ⟨⟨0, by omega⟩, h0_lt⟩
    have hkmax_mem : kmax ∈ S_lt := Finset.max'_mem S_lt _
    have hkmax_lt : a kmax < t := (Finset.mem_filter.mp hkmax_mem).2
    have hkmax_ne_m : kmax.1 < m := by
      have hkm : kmax.1 ≤ m := Nat.le_of_lt_succ kmax.2
      by_contra hge
      have heq : kmax = ⟨m, by omega⟩ := Fin.ext (show kmax.1 = m by omega)
      rw [heq, ha_last] at hkmax_lt
      linarith [ht.2]
    refine ⟨⟨kmax.1, hkmax_ne_m⟩, hkmax_lt, ?_⟩
    have hnext_not : (⟨kmax.1 + 1, by omega⟩ : Fin (m + 1)) ∉ S_lt := by
      intro hmem
      have hle := Finset.le_max' S_lt _ hmem
      have : kmax.1 + 1 ≤ kmax.1 := hle
      omega
    rw [Finset.mem_filter] at hnext_not
    have hge : t ≤ hi ⟨kmax.1, hkmax_ne_m⟩ := by
      by_contra hlt; push Not at hlt
      exact hnext_not ⟨Finset.mem_univ _, hlt⟩
    exact lt_of_le_of_ne hge (fun heq => hnot (heq ▸ ha_mem _))
  -- Construct branches on each interval I_i = Ioo (lo i) (hi i)
  have hbr : ∀ i : Fin m, ∃ γ : Fin n → ℝ → ℂ,
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i), P.eval (γ j r) = unitCirc r) ∧
      (∀ j, ∀ r ∈ Ioo (lo i) (hi i),
        HasStrictDerivAt (γ j) (unitCirc' r / P.derivative.eval (γ j r)) r) ∧
      (∀ j, ContinuousOn (fun r => unitCirc' r / P.derivative.eval (γ j r)) (Ioo (lo i) (hi i))) ∧
      (∀ r ∈ Ioo (lo i) (hi i), Function.Injective (fun j => γ j r)) ∧
      (∀ r ∈ Ioo (lo i) (hi i), ∀ z : ℂ, P.eval z = unitCirc r → ∃ j, γ j r = z) :=
    fun i => exists_branches_on_Ioo_circ hn hPm hPd (hlo_lt_hi i) (hIoo_reg i)
  choose γ hγP hγ_deriv hγ'_cont hγ_inj hγ_surj using hbr
  let γ' : Fin m → Fin n → ℝ → ℂ := fun i j r => unitCirc' r / P.derivative.eval (γ i j r)
  -- Each branch is injective on its interval
  have hγ_injOn : ∀ (i : Fin m) (j : Fin n), InjOn (γ i j) (Ioo (lo i) (hi i)) := by
    intro i j r₁ hr₁ r₂ hr₂ heq
    have h1 : unitCirc r₁ = unitCirc r₂ := by
      rw [← hγP i j r₁ hr₁, ← hγP i j r₂ hr₂, heq]
    exact unitCirc_injOn_Ioo (hIoo_sub i hr₁) (hIoo_sub i hr₂) h1
  -- Branch images are pairwise disjoint across Fin m x Fin n
  let imgSet : Fin m × Fin n → Set ℂ := fun p => γ p.1 p.2 '' Ioo (lo p.1) (hi p.1)
  have himg_disj : Pairwise fun p₁ p₂ : Fin m × Fin n => Disjoint (imgSet p₁) (imgSet p₂) := by
    intro p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hu : unitCirc t₁ = unitCirc t₂ := by
      rw [← hγP p₁.1 p₁.2 t₁ ht₁, ← hγP p₂.1 p₂.2 t₂ ht₂, heq]
    have ht_eq : t₁ = t₂ := unitCirc_injOn_Ioo (hIoo_sub p₁.1 ht₁) (hIoo_sub p₂.1 ht₂) hu
    subst ht_eq
    have hi_eq : p₁.1 = p₂.1 := by
      by_contra hne_i
      exact Set.disjoint_left.mp (hIoo_pair_disj hne_i) ht₁ ht₂
    have hj_eq : p₁.2 = p₂.2 := by
      cases p₁; cases p₂; dsimp only at hi_eq heq ⊢
      subst hi_eq
      exact hγ_inj _ t₁ ht₁ heq.symm
    exact hne (Prod.ext hi_eq hj_eq)
  -- Bad set F_bad of points mapping to unitCirc '' pts is finite
  let Fbad : Set ℂ := {z : ℂ | ∃ t ∈ pts, P.eval z = unitCirc t}
  have hFbad_fin : Fbad.Finite := by
    have hP_ne : P ≠ 0 := hPm.ne_zero
    have heq : Fbad = ⋃ t ∈ pts, {z : ℂ | P.eval z = unitCirc t} := by
      ext z; simp [Fbad]
    rw [heq]
    refine Set.Finite.biUnion (Finset.finite_toSet pts) fun t _ => ?_
    have hsub : {z : ℂ | P.eval z = unitCirc t} ⊆ ((P - C (unitCirc t)).roots.toFinset : Set ℂ) := by
      intro z hz
      dsimp only [mem_ofPred_eq] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots, Polynomial.IsRoot.def]
      · simp [hz]
      · intro h0
        have hdeg : (P - C (unitCirc t)).natDegree = n := by
          rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact hPd
          · rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, hPd]; omega
        rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    exact (Finset.finite_toSet _).subset hsub
  -- Lemniscate decomposition: lemniscate P = (⋃ p, imgSet p) ∪ Fbad
  have hlem_eq : Erdos114.lemniscate P = (⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, hteq⟩ := exists_unitCirc_of_norm_eq_one hz
      by_cases hmem : t ∈ pts
      · exact Or.inr ⟨t, hmem, hteq.symm⟩
      · obtain ⟨i, hi_t⟩ := hcover_Ico t ht hmem
        obtain ⟨j, hj⟩ := hγ_surj i t hi_t z hteq.symm
        exact Or.inl (mem_iUnion.mpr ⟨(i, j), t, hi_t, hj⟩)
    · rintro (hz | ⟨t, _, hteq⟩)
      · obtain ⟨⟨i, j⟩, t, ht, rfl⟩ := mem_iUnion.mp hz
        show ‖P.eval (γ i j t)‖ = 1
        rw [hγP i j t ht, unitCirc_norm]
      · show ‖P.eval z‖ = 1
        rw [hteq, unitCirc_norm]
  -- Hausdorff measure identity: μH[1] (lemniscate P) = ∑ p, ∫⁻ t in I_p, ofReal ‖γ' p t‖
  have hhaus_branch : ∀ p : Fin m × Fin n,
      MeasurableSet (imgSet p) ∧
      (μH[1] : Measure ℂ) (imgSet p) = ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ :=
    fun p => hausdorffMeasure_one_image_Ioo_eq (hlo_lt_hi p.1) (hγ_injOn p.1 p.2)
      (fun t ht => (hγ_deriv p.1 p.2 t ht).hasDerivAt) (hγ'_cont p.1 p.2)
  have hhaus_eq : Erdos114.lemniscateLength P =
      ∑ p : Fin m × Fin n, ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ := by
    rw [Erdos114.lemniscateLength, hlem_eq]
    have hdiff : (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad) =
        (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
      refine le_antisymm ?_ (measure_mono subset_union_left)
      calc (μH[1] : Measure ℂ) ((⋃ p : Fin m × Fin n, imgSet p) ∪ Fbad)
          ≤ (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) + (μH[1] : Measure ℂ) Fbad :=
            measure_union_le _ _
        _ = (μH[1] : Measure ℂ) (⋃ p : Fin m × Fin n, imgSet p) := by
            rw [hausdorffMeasure_one_finite_eq_zero hFbad_fin, add_zero]
    rw [hdiff, measure_iUnion himg_disj (fun p => (hhaus_branch p).1), tsum_fintype]
    exact Finset.sum_congr rfl fun p _ => (hhaus_branch p).2
  have hγ_cont : ∀ i j, ContinuousOn (γ i j) (Ioo (lo i) (hi i)) :=
    fun i j t ht => (hγ_deriv i j t ht).hasDerivAt.continuousAt.continuousWithinAt
  have hcroft_gen : ∀ (V : ℂ → ℝ), Continuous V → (∀ z, 0 ≤ V z) →
      (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount P V 1 θ h) =
        2 * ∑ p : Fin m × Fin n,
          ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal (V (γ p.1 p.2 t) * ‖γ' p.1 p.2 t‖) := by
    intro V hV_cont hV_nn
    have hwc_ae : ∀ θ : ℝ,
        (fun h : ℝ => weightedCount P V 1 θ h) =ᵐ[volume]
        (fun h : ℝ => ∑ p : Fin m × Fin n,
          ∑' t : {t : ℝ // t ∈ Ioo (lo p.1) (hi p.1) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h},
            ENNReal.ofReal (V (γ p.1 p.2 t.1))) := by
      intro θ
      let badH : Set ℝ := (fun z : ℂ => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im) '' Fbad
      have hbadH_zero : volume badH = 0 := (hFbad_fin.image _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hbadH_zero] with h hh
      let lineMap : ℝ → ℂ := fun x =>
        Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
      let e : (Σ p : Fin m × Fin n, {t : ℝ // t ∈ Ioo (lo p.1) (hi p.1) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}) ≃
          {x : ℝ // ‖P.eval (lineMap x)‖ = 1} :=
        { toFun := fun s =>
            ⟨(Complex.exp (-(θ : ℂ) * Complex.I) * γ s.1.1 s.1.2 s.2.1).re, by
              set z₀ : ℂ := γ s.1.1 s.1.2 s.2.1
              have hz₀ : (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).im = h := s.2.2.2
              have hrot : lineMap (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).re = z₀ := by
                dsimp only [lineMap]
                rw [← hz₀, Complex.re_add_im, ← mul_assoc, ← Complex.exp_add]
                have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
                rw [this, Complex.exp_zero, one_mul]
              rw [hrot]
              show ‖P.eval (γ s.1.1 s.1.2 s.2.1)‖ = 1
              rw [hγP s.1.1 s.1.2 s.2.1 s.2.2.1, unitCirc_norm]⟩
          invFun := fun x => by
            have hx_lem : lineMap x.1 ∈ Erdos114.lemniscate P := x.2
            rw [hlem_eq] at hx_lem
            have hx_not_bad : lineMap x.1 ∉ Fbad := fun hbad => hh ⟨lineMap x.1, hbad, by
              dsimp only [lineMap]
              rw [← mul_assoc, ← Complex.exp_add]
              have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]; simp⟩
            have hx_u : ∃ p : Fin m × Fin n, lineMap x.1 ∈ imgSet p :=
              mem_iUnion.mp (hx_lem.resolve_right hx_not_bad)
            refine ⟨Classical.choose hx_u, ⟨Classical.choose (Classical.choose_spec hx_u),
              (Classical.choose_spec (Classical.choose_spec hx_u)).1, ?_⟩⟩
            rw [(Classical.choose_spec (Classical.choose_spec hx_u)).2]
            dsimp only [lineMap]
            rw [← mul_assoc, ← Complex.exp_add]
            have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]; simp
          left_inv := fun s => by
            rcases s with ⟨p, ⟨t, ht, him⟩⟩
            set z₀ : ℂ := γ p.1 p.2 t
            have hrot : lineMap (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).re = z₀ := by
              dsimp only [lineMap]
              rw [← him, Complex.re_add_im, ← mul_assoc, ← Complex.exp_add]
              have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]
            have haux : ∀ (q : Fin m × Fin n)
                (hq : lineMap (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).re ∈ imgSet q)
                (him' : (Complex.exp (-(θ : ℂ) * Complex.I) * γ q.1 q.2 (Classical.choose hq)).im = h),
                (⟨q, ⟨Classical.choose hq, (Classical.choose_spec hq).1, him'⟩⟩ :
                  Σ r : Fin m × Fin n, {t : ℝ // t ∈ Ioo (lo r.1) (hi r.1) ∧
                    (Complex.exp (-(θ : ℂ) * Complex.I) * γ r.1 r.2 t).im = h}) =
                ⟨p, ⟨t, ht, him⟩⟩ := by
              intro q hq him'
              have hqp : q = p := by
                by_contra hne
                have h1 : z₀ ∈ imgSet q := by rwa [hrot] at hq
                have h2 : z₀ ∈ imgSet p := ⟨t, ht, rfl⟩
                exact Set.disjoint_left.mp (himg_disj hne) h1 h2
              subst hqp
              congr 1
              apply Subtype.ext
              exact hγ_injOn q.1 q.2 (Classical.choose_spec hq).1 ht ((Classical.choose_spec hq).2.trans hrot)
            have hx_u : ∃ q : Fin m × Fin n,
                lineMap (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).re ∈ imgSet q :=
              ⟨p, hrot.symm ▸ ⟨t, ht, rfl⟩⟩
            convert haux (Classical.choose hx_u) (Classical.choose_spec hx_u) (by
              rw [(Classical.choose_spec (Classical.choose_spec hx_u)).2]
              dsimp only [lineMap]
              rw [← mul_assoc, ← Complex.exp_add]
              have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]; simp)
          right_inv := fun x => by
            apply Subtype.ext
            have hx_lem : lineMap x.1 ∈ Erdos114.lemniscate P := x.2
            rw [hlem_eq] at hx_lem
            have hx_not_bad : lineMap x.1 ∉ Fbad := fun hbad => hh ⟨lineMap x.1, hbad, by
              dsimp only [lineMap]
              rw [← mul_assoc, ← Complex.exp_add]
              have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
              rw [this, Complex.exp_zero, one_mul]; simp⟩
            have hx_u : ∃ p : Fin m × Fin n, lineMap x.1 ∈ imgSet p :=
              mem_iUnion.mp (hx_lem.resolve_right hx_not_bad)
            have hspec := (Classical.choose_spec (Classical.choose_spec hx_u)).2
            dsimp only
            rw [hspec]
            dsimp only [lineMap]
            rw [← mul_assoc, ← Complex.exp_add]
            have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]; simp }
      dsimp only [weightedCount]
      rw [← Equiv.tsum_eq e, ENNReal.tsum_sigma', tsum_fintype]
      refine Finset.sum_congr rfl fun p _ => tsum_congr fun t => ?_
      set z₀ : ℂ := γ p.1 p.2 t.1
      have hz₀ : (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).im = h := t.2.2
      have hrot : lineMap (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).re = z₀ := by
        dsimp only [lineMap]
        rw [← hz₀, Complex.re_add_im, ← mul_assoc, ← Complex.exp_add]
        have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
      simp only [e, Equiv.coe_fn_mk]
      change ENNReal.ofReal (V (lineMap (Complex.exp (-(θ : ℂ) * Complex.I) * z₀).re)) = ENNReal.ofReal (V z₀)
      rw [hrot]
    have hinner : ∀ θ : ℝ, ∫⁻ h : ℝ, weightedCount P V 1 θ h =
        ∑ p : Fin m × Fin n, ∫⁻ h : ℝ,
          ∑' t : {t : ℝ // t ∈ Ioo (lo p.1) (hi p.1) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h},
            ENNReal.ofReal (V (γ p.1 p.2 t.1)) := by
      intro θ
      rw [lintegral_congr_ae (hwc_ae θ),
        lintegral_finsetSum' (Finset.univ : Finset (Fin m × Fin n)) fun p _ =>
          (weighted_lintegral_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) hV_cont
            (hγ_cont p.1 p.2) θ).1]
    simp_rw [hinner]
    rw [lintegral_finsetSum' (Finset.univ : Finset (Fin m × Fin n)) fun p _ =>
      (weighted_crofton_1d_curve measurableSet_Ioo (hγ_deriv p.1 p.2) (hγ_cont p.1 p.2)
        (hγ'_cont p.1 p.2) hV_cont hV_nn).1]
    have hterm_eq : ∀ p : Fin m × Fin n,
        (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
          ∑' t : {t : ℝ // t ∈ Ioo (lo p.1) (hi p.1) ∧
            (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h},
            ENNReal.ofReal (V (γ p.1 p.2 t.1))) =
        2 * ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal (V (γ p.1 p.2 t) * ‖γ' p.1 p.2 t‖) :=
      fun p => (weighted_crofton_1d_curve measurableSet_Ioo (hγ_deriv p.1 p.2) (hγ_cont p.1 p.2)
        (hγ'_cont p.1 p.2) hV_cont hV_nn).2
    simp_rw [hterm_eq, ← Finset.mul_sum]
  have hcr_W : (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount P W 1 θ h) ≤
      2 * ∫⁻ z in {z : ℂ | ‖P.eval z‖ = 1}, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
    rw [hcroft_gen W hW_cont hW_nn]
    gcongr
    calc ∑ p : Fin m × Fin n,
            ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal (W (γ p.1 p.2 t) * ‖γ' p.1 p.2 t‖)
        ≤ ∑ p : Fin m × Fin n,
            ∫⁻ z in imgSet p, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) :=
          Finset.sum_le_sum fun p _ =>
            weighted_hausdorff_one_image_Ioo_le (hlo_lt_hi p.1)
              (fun t ht => (hγ_deriv p.1 p.2 t ht).hasDerivAt) (hγ'_cont p.1 p.2)
              (hγ_injOn p.1 p.2) hW_cont hW_nn
      _ = ∫⁻ z in ⋃ p : Fin m × Fin n, imgSet p, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
          rw [lintegral_iUnion (fun p => (hhaus_branch p).1) himg_disj, tsum_fintype]
      _ ≤ ∫⁻ z in {z : ℂ | ‖P.eval z‖ = 1}, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
          refine lintegral_mono_set ?_
          have : ⋃ p : Fin m × Fin n, imgSet p ⊆ Erdos114.lemniscate P := by
            rw [hlem_eq]; exact subset_union_left
          exact this
  have hlen_lt_top : (μH[1] : Measure ℂ) {z : ℂ | ‖P.eval z‖ = 1} < ⊤ := by
    have h1 := hcroft_gen (fun _ => 1) continuous_const (fun _ => zero_le_one)
    simp only [one_mul] at h1
    rw [← hhaus_eq] at h1
    obtain ⟨R, hR_pos, hR_bd⟩ := poly_norm_bound_of_eval_le hPm (by omega) 1 zero_le_one
    have hbd_pt : ∀ θ h : ℝ, weightedCount P (fun _ => 1) 1 θ h ≤
        (Icc (-R) R).indicator (fun _ => ENNReal.ofReal (2 * (n : ℝ))) h := by
      intro θ h
      have hfin := lemniscate_line_roots_finite_and_card_le (by omega) hPm hPd θ h
      by_cases hh : h ∈ Icc (-R) R
      · rw [Set.indicator_of_mem hh]
        dsimp only [weightedCount]
        rw [tsum_eq_sum (s := hfin.1.toFinset.attach.map
          ⟨fun x => ⟨x.1, hfin.1.mem_toFinset.mp x.2⟩, fun a b hab => by
            apply Subtype.ext; simpa using congrArg Subtype.val hab⟩)]
        · rw [Finset.sum_map, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
            ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_natCast]
          apply ENNReal.ofReal_le_ofReal
          have hc : hfin.1.toFinset.card = ({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard := (Set.ncard_eq_toFinset_card _ hfin.1).symm
          exact_mod_cast hc.le.trans hfin.2
        · intro x hx; exfalso; apply hx; rw [Finset.mem_map]
          exact ⟨⟨x.1, hfin.1.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, rfl⟩
      · have hempty : IsEmpty {x : ℝ // ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} := by
          refine ⟨fun x => hh ?_⟩
          have hz_norm := hR_bd _ (le_of_eq x.2)
          have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I)‖ =
              ‖(x.1 : ℂ) + (h : ℂ) * Complex.I‖ := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have him : |h| ≤ ‖(x.1 : ℂ) + (h : ℂ) * Complex.I‖ := by
            simpa using Complex.abs_im_le_norm ((x.1 : ℂ) + (h : ℂ) * Complex.I)
          exact abs_le.mp (by linarith)
        simp [weightedCount, tsum_empty]
    have h2_lt : 2 * Erdos114.lemniscateLength P < ⊤ := by
      rw [← h1]
      calc (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount P (fun _ => 1) 1 θ h)
          ≤ ∫⁻ _θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
              (Icc (-R) R).indicator (fun _ => ENNReal.ofReal (2 * (n : ℝ))) h :=
            lintegral_mono fun θ => lintegral_mono fun h => hbd_pt θ h
        _ = (ENNReal.ofReal (2 * (n : ℝ)) * volume (Icc (-R) R)) * volume (Ioo (0 : ℝ) Real.pi) := by
            rw [setLIntegral_const, lintegral_indicator measurableSet_Icc, setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top) measure_Ioo_lt_top
    have hne : Erdos114.lemniscateLength P ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at h2_lt
      exact lt_irrefl ⊤ h2_lt
    exact lt_top_iff_ne_top.mpr hne
  have hreg_ae : ∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume, ∀ x : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0 := by
    intro θ
    let badH : Set ℝ := (fun z : ℂ => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im) '' Fbad
    have hbadH_zero : volume badH = 0 := (hFbad_fin.image _).measure_zero volume
    have hbranch_ae : ∀ p : Fin m × Fin n, ∀ᵐ h : ℝ ∂volume,
        ∀ t ∈ Ioo (lo p.1) (hi p.1),
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h →
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im ≠ 0 := by
      intro p
      let f : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im
      let f' : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im
      let Z : Set ℝ := Ioo (lo p.1) (hi p.1) ∩ f' ⁻¹' {0}
      have hnull : volume (f '' Z) = 0 := by
        refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
          (f' := fun t => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' t)) ?_ ?_
        · intro t ht
          have hd1 : HasDerivAt (fun s => Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 s)
              (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t) t :=
            (hγ_deriv p.1 p.2 t ht.1).hasDerivAt.const_mul _
          exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd1).hasDerivWithinAt.hasFDerivWithinAt
        · intro t ht
          rw [det_smulRight_real]
          exact ht.2
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with h hh
      intro t ht hft hf't
      exact hh ⟨t, ⟨ht, hf't⟩, hft⟩
    have hall_ae : ∀ᵐ h : ℝ ∂volume, ∀ p : Fin m × Fin n,
        ∀ t ∈ Ioo (lo p.1) (hi p.1),
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h →
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im ≠ 0 :=
      ae_all_iff.mpr hbranch_ae
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero, hall_ae] with h hh_not_bad hh_br
    intro x hx
    set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z : ℂ := u * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hconj_u : Complex.exp (-(θ : ℂ) * Complex.I) = starRingEnd ℂ u := by
      dsimp only [u]
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hrot_z : Complex.exp (-(θ : ℂ) * Complex.I) * z = (x : ℂ) + (h : ℂ) * Complex.I := by
      dsimp only [z, u]
      rw [← mul_assoc, ← Complex.exp_add]
      have hexp : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
      rw [hexp, Complex.exp_zero, one_mul]
    have him_z : (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h := by
      rw [hrot_z]; simp
    have hz_not_bad : z ∉ Fbad := by
      intro hz_bad
      exact hh_not_bad ⟨z, hz_bad, him_z⟩
    have hz_mem : z ∈ Erdos114.lemniscate P := hx
    rw [hlem_eq] at hz_mem
    rcases hz_mem with hz_img | hz_bad
    · obtain ⟨p, t, ht, hγ_eq_z⟩ := mem_iUnion.mp hz_img
      rw [← hγ_eq_z] at him_z ⊢
      have hf'_ne : (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im ≠ 0 :=
        hh_br p t ht him_z
      have hPz : P.eval (γ p.1 p.2 t) = unitCirc t := hγP p.1 p.2 t ht
      have hP'z_ne : P.derivative.eval (γ p.1 p.2 t) ≠ 0 := hIoo_reg p.1 t ht _ hPz
      have hγ'_eq : γ' p.1 p.2 t = Complex.I * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t) := by
        simp only [γ', unitCirc', unitCirc, hPz]
      have him_eq : (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im =
          (starRingEnd ℂ u * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t)).re := by
        rw [hγ'_eq, hconj_u]
        have hmul : starRingEnd ℂ u * (Complex.I * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t)) =
            Complex.I * (starRingEnd ℂ u * P.eval (γ p.1 p.2 t) / P.derivative.eval (γ p.1 p.2 t)) := by
          ring
        rw [hmul, Complex.mul_im]
        simp
      rw [him_eq] at hf'_ne
      set w : ℂ := P.eval (γ p.1 p.2 t)
      set d : ℂ := P.derivative.eval (γ p.1 p.2 t)
      have hdiv_re : (starRingEnd ℂ u * w / d).re =
          (starRingEnd ℂ u * w * starRingEnd ℂ d).re / Complex.normSq d := by
        rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      rw [hdiv_re] at hf'_ne
      have hre_ne : (starRingEnd ℂ u * w * starRingEnd ℂ d).re ≠ 0 := by
        intro h0; rw [h0, zero_div] at hf'_ne; exact hf'_ne rfl
      have hconj_eq : starRingEnd ℂ (starRingEnd ℂ u * w * starRingEnd ℂ d) =
          starRingEnd ℂ w * d * u := by
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have hre_conj : (starRingEnd ℂ w * d * u).re =
          (starRingEnd ℂ u * w * starRingEnd ℂ d).re := by
        rw [← hconj_eq, Complex.conj_re]
      rw [hre_conj]
      exact hre_ne
    · exact absurd hz_bad hz_not_bad
  exact ⟨hcr_W, hlen_lt_top, hreg_ae⟩

private lemma main_H2_core :
    ∀ n : ℕ, 28 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2; let b : ℝ := (1 - x) / 2;
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
      (∃ z w, q.derivative.IsRoot z ∧ q.derivative.IsRoot w ∧ q.eval z ≠ q.eval w) →
      2 * Real.pi * b ^ 2 * (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
        (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
        (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
        (∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2 ≤
      (∫ z in {z : ℂ | ‖q.eval z‖ = 1},
        ‖(1 / 2 : ℂ) *
          (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative.eval z‖ ^ 2
          ∂(μH[1])) - 2 * Real.pi * a ^ 2 := by
  intro n hn
  dsimp only
  intro q hqm hqd hqcrit _
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  set x : ℝ := 1 / (n : ℝ)
  set a : ℝ := (1 + x) / 2
  set b : ℝ := (1 - x) / 2
  set Qq : ℂ[X] := C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))
  set W : ℂ → ℝ := fun z => ‖(1 / 2 : ℂ) * Qq.derivative.eval z‖ ^ 2
  have hW_cont : Continuous W :=
    ((continuous_const.mul Qq.derivative.continuous).norm).pow 2
  have hW_nn : ∀ z : ℂ, 0 ≤ W z := fun z => sq_nonneg _
  set FQ : ℂ → ℂ := fun z => z ^ (n - 1) *
    (qNorm n q z) ^ ((1 - 1 / (n : ℂ)) / 2) *
    (qDerivNorm n q z) ^ (1 / 2 : ℂ)
  have hcrit_le : ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1 :=
    fun z hz => (hqcrit z hz).le
  -- Uniform radius bound for {z | ‖q.eval z‖ ≤ 2^n}
  obtain ⟨R₀, hR₀_pos, hR₀_bd⟩ := poly_norm_bound_of_eval_le hqm (by omega) ((2 : ℝ) ^ n) (by positivity)
  have hR₀ : ∀ r ∈ Icc (1 : ℝ) 2, ∀ z : ℂ, ‖q.eval z‖ = r ^ n → ‖z‖ ≤ R₀ := by
    intro r hr z hz
    exact hR₀_bd z (by rw [hz]; exact pow_le_pow_left₀ (by linarith [hr.1]) hr.2 n)
  -- Uniform bound on W on closedBall 0 R₀
  obtain ⟨M_W, hM_W_bd⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    hW_cont.continuousOn
  have hM_W_nn : 0 ≤ M_W := by
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) R₀ := Metric.mem_closedBall_self hR₀_pos.le
    exact le_trans (norm_nonneg _) (hM_W_bd 0 h0)
  -- Sequence r_k = 1 + 1/(k + 1) → 1⁺
  let rseq : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have hr_gt_one : ∀ k, 1 < rseq k := fun k => by
    dsimp only [rseq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hr_mem : ∀ k, rseq k ∈ Icc (1 : ℝ) 2 := fun k => by
    dsimp only [rseq]
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by linarith [hr_gt_one k], by linarith⟩
  have hr_tend : Tendsto rseq atTop (nhds 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [rseq] using tendsto_const_nhds.add h1
  -- Domination of weightedCount q W (rseq k ^ n) θ h
  let g_in : ℝ → ℝ≥0∞ := (Icc (-R₀) R₀).indicator (fun _ => ENNReal.ofReal (2 * (n : ℝ) * M_W))
  have hg_in_int : ∫⁻ h : ℝ, g_in h ≠ ⊤ := by
    dsimp only [g_in]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne
  have hdom_pt : ∀ k θ h, weightedCount q W (rseq k ^ n) θ h ≤ g_in h := by
    intro k θ h
    have hrk_pos : 0 < rseq k := by linarith [hr_gt_one k]
    let Sk : Set ℝ := {x : ℝ | ‖q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = rseq k ^ n}
    have hSk_fin := line_roots_finite_and_card_le hn1 hqm hqd (pow_pos hrk_pos n) θ h
    by_cases hh : h ∈ Icc (-R₀) R₀
    · rw [show g_in h = ENNReal.ofReal (2 * (n : ℝ) * M_W) by simp [g_in, Set.indicator_of_mem hh]]
      have hwc : weightedCount q W (rseq k ^ n) θ h =
          ∑ x ∈ hSk_fin.1.toFinset,
            ENNReal.ofReal (W (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) := by
        dsimp only [weightedCount]
        rw [tsum_eq_sum (s := hSk_fin.1.toFinset.attach.map
          ⟨fun x => ⟨x.1, hSk_fin.1.mem_toFinset.mp x.2⟩,
            fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩)]
        · rw [Finset.sum_map]
          change (∑ x ∈ hSk_fin.1.toFinset.attach,
            ENNReal.ofReal (W (Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I)))) = _
          exact Finset.sum_attach hSk_fin.1.toFinset
            (fun x => ENNReal.ofReal (W (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))))
        · intro x hx
          exfalso; apply hx
          rw [Finset.mem_map]
          exact ⟨⟨x.1, hSk_fin.1.mem_toFinset.mpr x.2⟩, Finset.mem_attach _ _, rfl⟩
      rw [hwc]
      calc ∑ x ∈ hSk_fin.1.toFinset,
              ENNReal.ofReal (W (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)))
          ≤ ∑ _x ∈ hSk_fin.1.toFinset, ENNReal.ofReal M_W := by
            refine Finset.sum_le_sum fun x hx => ENNReal.ofReal_le_ofReal ?_
            have hz_norm : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≤ R₀ :=
              hR₀ (rseq k) (hr_mem k) _ (hSk_fin.1.mem_toFinset.mp hx)
            have hbd := hM_W_bd (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) (by simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm)
            rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn _)] at hbd
            exact hbd
        _ = (hSk_fin.1.toFinset.card : ℝ≥0∞) * ENNReal.ofReal M_W := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (2 * (n : ℝ) * M_W) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have hcard : (hSk_fin.1.toFinset.card : ℝ) ≤ 2 * (n : ℝ) := by
              have h1 : hSk_fin.1.toFinset.card = Sk.ncard := (Set.ncard_eq_toFinset_card Sk hSk_fin.1).symm
              exact_mod_cast h1.le.trans hSk_fin.2
            exact mul_le_mul_of_nonneg_right hcard hM_W_nn
    · have hempty : IsEmpty {x : ℝ // ‖q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = rseq k ^ n} := by
        refine ⟨fun x => hh ?_⟩
        have hz_norm := hR₀ (rseq k) (hr_mem k) _ x.2
        have h1 : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x.1 : ℂ) + (h : ℂ) * Complex.I)‖ =
            ‖(x.1 : ℂ) + (h : ℂ) * Complex.I‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have h2 : |h| ≤ ‖(x.1 : ℂ) + (h : ℂ) * Complex.I‖ := by
          simpa using Complex.abs_im_le_norm ((x.1 : ℂ) + (h : ℂ) * Complex.I)
        exact abs_le.mp (by linarith)
      simp [weightedCount, tsum_empty]
  -- For each k, get the lower bound and measurability from weighted_bessel_gt_one + weighted_crofton_gt_one_eq
  have hk_data : ∀ k : ℕ,
      (∀ θ : ℝ, AEMeasurable (fun h : ℝ => weightedCount q W (rseq k ^ n) θ h) volume) ∧
      AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, weightedCount q W (rseq k ^ n) θ h)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
      ENNReal.ofReal (2 * (2 * Real.pi * rseq k * (a ^ 2 * rseq k ^ (2 * n) +
        b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2))) ≤
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount q W (rseq k ^ n) θ h := by
    intro k
    obtain ⟨r₀, Φ, hr₀, hr₀_lt, hΦ_diff, hΦ_Q, hΦ_inj, hbessel_k⟩ :=
      weighted_bessel_gt_one hn2 hqm hqd hcrit_le (hr_gt_one k)
    have hcr := weighted_crofton_gt_one_eq hn2 hqm hqd hr₀ hr₀_lt hΦ_diff hΦ_Q hΦ_inj hW_cont hW_nn
    refine ⟨hcr.1, hcr.2.1, ?_⟩
    rw [hcr.2.2]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let γ : ℝ → ℂ := fun t => Φ ((rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hγ_cont : Continuous (fun t : ℝ => W (γ t) * ‖deriv γ t‖) := by
      have hrk_pos : 0 < rseq k := by linarith [hr_gt_one k]
      have hU_open : IsOpen {w : ℂ | r₀ < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hcm_mem : ∀ t : ℝ, (rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ {w : ℂ | r₀ < ‖w‖} :=
        fun t => by
          show r₀ < ‖(rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₀_lt
      have hγ'_eq : ∀ t : ℝ, deriv γ t =
          deriv Φ ((rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
            ((rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I) := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => (rseq k : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
            ((rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
          have hc := hasDerivAt_circleMap 0 (rseq k) t
          convert hc using 1
          · ext s; simp [circleMap]
          · simp [circleMap]
        have hcomp := (hΦ_diff.differentiableAt (hU_open.mem_nhds (hcm_mem t))).hasDerivAt.scomp t h1
        have h2 : HasDerivAt γ (deriv Φ ((rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) *
            ((rseq k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t := by
          simpa [γ, Function.comp_def, smul_eq_mul, mul_comm] using hcomp
        exact h2.deriv
      simp_rw [hγ'_eq]
      exact (hW_cont.comp (hΦ_diff.continuousOn.comp_continuous (by fun_prop) hcm_mem)).mul
        ((((hΦ_diff.deriv hU_open).continuousOn.comp_continuous (by fun_prop) hcm_mem).mul
          (by fun_prop)).norm)
    have hint_eq : ENNReal.ofReal (∫ t in (0 : ℝ)..(2 * Real.pi), W (γ t) * ‖deriv γ t‖) =
        ∫⁻ t in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (W (γ t) * ‖deriv γ t‖) := by
      rw [intervalIntegral.integral_of_le h2pi_pos.le,
        ofReal_integral_eq_lintegral_ofReal
          (hγ_cont.integrableOn_Ioc) (ae_of_all _ fun t => mul_nonneg (hW_nn _) (norm_nonneg _)),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    gcongr
    rw [← hint_eq]
    exact ENNReal.ofReal_le_ofReal hbessel_k
  -- Apply reverse Fatou (inner in h, outer in θ)
  obtain ⟨hcr1_le, hlen_lt_top, hreg_ae⟩ := weighted_crofton_eq_one_le hn2 hqm hqd hW_cont hW_nn
  have hinner_le : ∀ θ : ℝ,
      Filter.limsup (fun k => ∫⁻ h : ℝ, weightedCount q W (rseq k ^ n) θ h) atTop ≤
      ∫⁻ h : ℝ, weightedCount q W 1 θ h := by
    intro θ
    have hfatou := limsup_lintegral_le_ae g_in (fun k => (hk_data k).1 θ)
      (fun k => ae_of_all _ fun h => hdom_pt k θ h) hg_in_int
    refine le_trans hfatou (lintegral_mono_ae ?_)
    filter_upwards [hreg_ae θ] with h hreg
    exact limsup_weightedCount_le_at_regular_line hn1 hqm hqd hW_cont hW_nn hR₀ θ h
      hr_tend hr_mem hreg
  let G_out : ℝ → ℝ≥0∞ := fun _ => ∫⁻ h : ℝ, g_in h
  have hG_out_int : ∫⁻ θ in Ioo (0 : ℝ) Real.pi, G_out θ ≠ ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hg_in_int measure_Ioo_lt_top.ne
  have houter_fatou := limsup_lintegral_le_ae (μ := volume.restrict (Ioo (0 : ℝ) Real.pi))
    G_out (fun k => (hk_data k).2.1)
    (fun k => ae_of_all _ fun θ => lintegral_mono fun h => hdom_pt k θ h) hG_out_int
  have hlimsup_le :
      Filter.limsup (fun k => ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount q W (rseq k ^ n) θ h) atTop ≤
      2 * ∫⁻ z in {z : ℂ | ‖q.eval z‖ = 1}, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) :=
    le_trans houter_fatou (le_trans (lintegral_mono hinner_le) hcr1_le)
  -- Lower bound on limsup from hk_data
  let Lval : ℝ := 2 * Real.pi * (a ^ 2 + b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2)
  have hL_tend : Tendsto (fun k => ENNReal.ofReal (2 * (2 * Real.pi * rseq k *
      (a ^ 2 * rseq k ^ (2 * n) + b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2))))
      atTop (nhds (ENNReal.ofReal (2 * Lval))) := by
    have hreal : Tendsto (fun k => 2 * (2 * Real.pi * rseq k *
        (a ^ 2 * rseq k ^ (2 * n) + b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2)))
        atTop (nhds (2 * Lval)) := by
      have h1 : Tendsto (fun k => 2 * (2 * Real.pi * rseq k *
          (a ^ 2 * rseq k ^ (2 * n) + b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2)))
          atTop (nhds (2 * (2 * Real.pi * 1 *
            (a ^ 2 * (1 : ℝ) ^ (2 * n) + b ^ 2 * (‖circleIntegral FQ 0 (R0 n q)‖ / (2 * Real.pi)) ^ 2)))) :=
        ((tendsto_const_nhds.mul hr_tend).mul
          ((tendsto_const_nhds.mul (hr_tend.pow (2 * n))).add tendsto_const_nhds)).const_mul 2
      simpa [Lval] using h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hL_le_limsup : ENNReal.ofReal (2 * Lval) ≤
      Filter.limsup (fun k => ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, weightedCount q W (rseq k ^ n) θ h) atTop := by
    rw [← hL_tend.limsup_eq]
    exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun k => (hk_data k).2.2) (by isBoundedDefault) (by isBoundedDefault)
  have h2_le : 2 * ENNReal.ofReal Lval ≤
      2 * ∫⁻ z in {z : ℂ | ‖q.eval z‖ = 1}, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
    have h1 := le_trans hL_le_limsup hlimsup_le
    rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h1
  have hL_le_lint : ENNReal.ofReal Lval ≤
      ∫⁻ z in {z : ℂ | ‖q.eval z‖ = 1}, ENNReal.ofReal (W z) ∂(μH[1] : Measure ℂ) := by
    have hmul := mul_le_mul_of_nonneg_left h2_le (by positivity : (0 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hmul
  -- Convert lintegral to Bochner integral on {z | ‖q.eval z‖ = 1}
  have hW_int : IntegrableOn W {z : ℂ | ‖q.eval z‖ = 1} (μH[1] : Measure ℂ) := by
    have hclosed : IsClosed {z : ℂ | ‖q.eval z‖ = 1} :=
      isClosed_singleton.preimage (q.continuous.norm)
    have hbdd : ∀ z ∈ {z : ℂ | ‖q.eval z‖ = 1}, ‖W z‖ ≤ M_W := by
      intro z hz
      have hz_norm : ‖z‖ ≤ R₀ := hR₀ 1 ⟨le_rfl, by norm_num⟩ z (by simpa using hz)
      exact hM_W_bd z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm)
    exact IntegrableOn.of_bound hlen_lt_top hW_cont.aestronglyMeasurable M_W
      (ae_restrict_of_forall_mem hclosed.measurableSet hbdd)
  rw [← ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ fun z => hW_nn z)] at hL_le_lint
  have hL_le_int : Lval ≤ ∫ z in {z : ℂ | ‖q.eval z‖ = 1}, W z ∂(μH[1] : Measure ℂ) :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => hW_nn z)).mp hL_le_lint
  -- Match FQ and R0 n q with the target statement
  have hFQ_eq : FQ = fun z : ℂ => z ^ (n - 1) *
      (q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ) := rfl
  have hR0_eq : R0 n q = ∑ k ∈ Finset.range (n + 1), ‖q.coeff k‖ + 1 := rfl
  dsimp only [Lval, W, Qq] at hL_le_int
  rw [hFQ_eq, hR0_eq] at hL_le_int
  linarith

end
end OMA.Erdos114ExteriorCoeffK1

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.Erdos114ExteriorCoeffK1.main_H2_core
