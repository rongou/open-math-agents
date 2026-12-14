import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1 (lem:exterior-parseval,
exterior Parseval lower bound on lemniscate length via the degree-n exterior coefficient).

For n >= 28 and a monic degree-n polynomial Q whose critical values all lie in the closed unit
disk, put Q_r(z) = r^(-n) * Q(r * z) for r > 1.
- H1 (exterior conformal map and Parseval on regular level |Q(z)| = r^n): for every r > 1,
  the exterior conformal map f_Q with Q(f_Q(w)) = w^n and sqrt(f_Q'(w)) = 1 + sum_{j>=1} h_j w^(-j)
  gives 2 pi (1 + |h_n|^2 / r^(2n)) <= lemniscateLength Q_r, where |h_n| = norm(hInt n Q) / (2 pi).
- H2 (lemniscate-length upper semicontinuity as r -> 1^+):
  liminf_{r -> 1^+} lemniscateLength Q_r <= lemniscateLength Q.

Taking liminf as r -> 1^+ in H1 and combining with H2 yields 2 pi (1 + |h_n|^2) <= lemniscateLength Q.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set Filter

/-- Exterior Parseval lower bound on the dilated regular lemniscate Q_r(z) = r^(-n) Q(r z)
for every r > 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    ∀ r : ℝ, 1 < r →
      ENNReal.ofReal (2 * Real.pi * (1 + (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
        (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
        (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
        (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2 /
        r ^ (2 * n))) ≤
      Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X))

/-- Upper semicontinuity of lemniscate length along the exterior dilation r -> 1^+. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    Filter.liminf (fun r : ℝ =>
      Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)))
      (nhdsWithin 1 (Set.Ioi 1)) ≤
    Erdos114.lemniscateLength Q

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn Q hQ hdQ hcrit
  set y : ℝ := ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)
  let f : ℝ → ENNReal := fun r => ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2 / r ^ (2 * n)))
  let g : ℝ → ENNReal := fun r =>
    Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X))
  haveI : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hle : f ≤ᶠ[nhdsWithin 1 (Set.Ioi 1)] g := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h1 n hn Q hQ hdQ hcrit r hr
  have hcont : ContinuousAt f 1 := by
    have hpow : ContinuousAt (fun r : ℝ => r ^ (2 * n)) 1 :=
      (continuous_pow (2 * n)).continuousAt
    have hdiv : ContinuousAt (fun r : ℝ => y ^ 2 / r ^ (2 * n)) 1 :=
      continuousAt_const.div hpow (by norm_num)
    have hinner : ContinuousAt (fun r : ℝ => 2 * Real.pi * (1 + y ^ 2 / r ^ (2 * n))) 1 :=
      continuousAt_const.mul (continuousAt_const.add hdiv)
    exact ENNReal.continuous_ofReal.continuousAt.comp hinner
  have htend : Filter.Tendsto f (nhdsWithin 1 (Set.Ioi 1))
      (nhds (ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)))) := by
    have h1val : f 1 = ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) := by
      simp [f]
    rw [← h1val]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  calc
    ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2))
      = Filter.liminf f (nhdsWithin 1 (Set.Ioi 1)) := htend.liminf_eq.symm
    _ ≤ Filter.liminf g (nhdsWithin 1 (Set.Ioi 1)) := Filter.liminf_le_liminf hle
    _ ≤ Erdos114.lemniscateLength Q := h2 n hn Q hQ hdQ hcrit

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1


namespace OMAOuterCase1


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

theorem omp1 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.Erdos114ExteriorParseval.main_H1

end OMAOuterCase1


namespace OMAOuterCase2


/-!
Proof of OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2:
Upper semicontinuity of lemniscate length as r -> 1^+ via Crofton identity and reverse Fatou.
-/

namespace OMA.Erdos114CroftonLemniscate

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

-- Section 1: 1D Hausdorff measure equals arc length for injective C1 curves in C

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

private lemma area_formula_real {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, f' x ≠ 0 → HasStrictDerivAt f (f' x) x) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |f' x| := by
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
    have hL : (Lc : ℝ →L[ℝ] ℝ) = L x := by
      ext
      rfl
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
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |f' x| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by have := hs0 x hx; rw [hLdet] at this; simp [this])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      have hdet_eq : ∫⁻ x in s ∩ D n, ENNReal.ofReal |f' x| =
          ∫⁻ x in s ∩ D n, ENNReal.ofReal |(L x).det| :=
        setLIntegral_congr_fun (hs.inter (hDm n)) (fun x _ => by rw [hLdet])
      rw [hdet_eq, lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hfd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right

private lemma lintegral_encard_curve_proj {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (θ : ℝ) :
    AEMeasurable (fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞)) volume ∧
    ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      ∫⁻ r in s, ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im| := by
  let f : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im
  let f' : ℝ → ℝ := fun r => (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r).im
  have hst : ∀ r ∈ s, HasStrictDerivAt f (f' r) r := by
    intro r hr
    have h1 : HasStrictDerivAt (fun t : ℝ => Complex.exp (-(θ : ℂ) * Complex.I) * γ t)
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ' r) r :=
      (hγ r hr).const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
    exact Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt r h1
  obtain ⟨g, hgm, hgae, hge⟩ := area_formula_real hs
    (fun r hr => (hst r hr).hasDerivAt.hasDerivWithinAt)
    (fun r hr _ => hst r hr)
  have hgae' : g =ᵐ[volume] fun h : ℝ =>
      (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) := by
    filter_upwards [hgae] with h hh
    rw [hh]
    congr 2
    ext r
    simp [f, and_comm]
  refine ⟨hgm.aemeasurable.congr hgae', ?_⟩
  rw [← hge]
  exact lintegral_congr_ae hgae'.symm

private lemma crofton_1d_curve {γ γ' : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hγ : ∀ r ∈ s, HasStrictDerivAt γ (γ' r) r) (hγ'_cont : ContinuousOn γ' s) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      ∫⁻ h : ℝ, (({r ∈ s | (Complex.exp (-(θ : ℂ) * Complex.I) * γ r).im = h}).encard : ℝ≥0∞) =
      2 * ∫⁻ r in s, ENNReal.ofReal ‖γ' r‖ := by
  simp_rw [fun θ => (lintegral_encard_curve_proj hs hγ θ).2]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s)) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(p.1 : ℂ) * Complex.I) * γ' p.2).im|)
        ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ (hγ'_cont.comp continuousOn_snd fun p hp => hp.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod_meas : MeasurableSet ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) :=
      measurableSet_Ioo.prod hs
    have hrest : (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict s) =
        volume.restrict ((Set.Ioo (0 : ℝ) Real.pi) ×ˢ s) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hrest]
    exact hcont.aemeasurable hprod_meas
  rw [lintegral_lintegral_swap hmeas]
  simp_rw [lintegral_abs_im_exp_neg_mul]
  have h2 : ∀ r : ℝ, ENNReal.ofReal (2 * ‖γ' r‖) = 2 * ENNReal.ofReal ‖γ' r‖ := fun r => by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  simp_rw [h2]
  rw [lintegral_const_mul' 2 _ (by simp)]

-- Section 3a: Complex derivative helpers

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

private lemma encard_biUnion_finset {α ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → Set α)
    (hdisj : (t : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ t, f i).encard = ∑ i ∈ t, (f i).encard := by
  induction t using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    rw [Set.encard_union_eq hdisj_a, ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private lemma crofton_lemniscate_eq_hausdorff {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hPm : P.Monic) (hPd : P.natDegree = n) :
    let Ncirc : ℝ → ℝ → ℝ := fun θ h =>
      (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
    (∀ θ : ℝ, Integrable (fun h => Ncirc θ h) volume) ∧
    IntegrableOn (fun θ => ∫ h : ℝ, Ncirc θ h) (Ioo (0 : ℝ) Real.pi) volume ∧
    ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc θ h) =
      2 * Erdos114.lemniscateLength P ∧
    (∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume, ∀ x : ℝ,
      ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        P.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0) := by
  intro Ncirc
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
  -- For each θ, relate the line intersection count to the sum of branch counts for a.e. h
  have hline_ae : ∀ θ : ℝ, ∀ᵐ h : ℝ ∂volume,
      (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) =
      ∑ p : Fin m × Fin n,
        (({t ∈ Ioo (lo p.1) (hi p.1) |
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞) := by
    intro θ
    let badH : Set ℝ := (fun z : ℂ => (Complex.exp (-(θ : ℂ) * Complex.I) * z).im) '' Fbad
    have hbadH_fin : badH.Finite := hFbad_fin.image _
    have hbadH_zero : volume badH = 0 := hbadH_fin.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hbadH_zero] with h hh
    let lineMap : ℝ → ℂ := fun x =>
      Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hline_inj : Function.Injective lineMap := by
      intro x₁ x₂ heq
      have h1 : (x₁ : ℂ) + (h : ℂ) * Complex.I = (x₂ : ℂ) + (h : ℂ) * Complex.I :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) heq
      have h2 := congr_arg Complex.re h1
      simpa using h2
    have hset_eq : {x : ℝ | ‖P.eval (lineMap x)‖ = 1} =
        ⋃ p ∈ (Finset.univ : Finset (Fin m × Fin n)), {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left]
      constructor
      · intro hx
        have hx' : lineMap x ∈ Erdos114.lemniscate P := hx
        rw [hlem_eq] at hx'
        rcases hx' with hu | hbad
        · exact mem_iUnion.mp hu
        · exfalso; apply hh
          refine ⟨lineMap x, hbad, ?_⟩
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
      · rintro ⟨p, hp⟩
        have : lineMap x ∈ Erdos114.lemniscate P := by
          rw [hlem_eq]; exact Or.inl (mem_iUnion.mpr ⟨p, hp⟩)
        exact this
    have hdisj_x : ((Finset.univ : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)).PairwiseDisjoint
        (fun p => {x : ℝ | lineMap x ∈ imgSet p}) := by
      intro p₁ _ p₂ _ hne
      exact Set.disjoint_left.mpr fun x hx₁ hx₂ => Set.disjoint_left.mp (himg_disj hne) hx₁ hx₂
    have hcoe_sum : ∀ (s : Finset (Fin m × Fin n)) (f : Fin m × Fin n → ℕ∞),
        ((∑ i ∈ s, f i : ℕ∞) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]
    rw [hset_eq, encard_biUnion_finset Finset.univ _ hdisj_x, hcoe_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    -- Bijection between {x | lineMap x ∈ imgSet p} and {t ∈ I_p | (exp (-θ I) * γ p t).im = h}
    let toX : ℝ → ℝ := fun t => (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re
    have himg_eq : toX '' {t ∈ Ioo (lo p.1) (hi p.1) |
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} =
        {x : ℝ | lineMap x ∈ imgSet p} := by
      ext x
      constructor
      · rintro ⟨t, ⟨ht, him⟩, rfl⟩
        refine ⟨t, ht, ?_⟩
        dsimp only [lineMap, toX]
        have hre_im : ((Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).re : ℂ) +
            (h : ℂ) * Complex.I = Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t := by
          rw [← him, Complex.re_add_im]
        rw [hre_im, ← mul_assoc, ← Complex.exp_add]
        have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
      · rintro ⟨t, ht, hteq⟩
        refine ⟨t, ⟨ht, ?_⟩, ?_⟩
        · rw [hteq]
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
        · dsimp only [toX]
          rw [hteq]
          simp only [lineMap, ← mul_assoc, ← Complex.exp_add]
          have : -(θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
          rw [this, Complex.exp_zero, one_mul]
          simp
    have htoX_inj : InjOn toX {t ∈ Ioo (lo p.1) (hi p.1) |
        (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h} := by
      rintro t₁ ⟨ht₁, him₁⟩ t₂ ⟨ht₂, him₂⟩ heq
      have hce : Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₁ =
          Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t₂ :=
        Complex.ext heq (by rw [him₁, him₂])
      have hge : γ p.1 p.2 t₁ = γ p.1 p.2 t₂ :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) hce
      exact hγ_injOn p.1 p.2 ht₁ ht₂ hge
    rw [← himg_eq, htoX_inj.encard_image]
  -- Bounds on Ncirc
  obtain ⟨R, hR_pos, hR_empty⟩ := lemniscate_line_empty_of_abs_gt (by omega) hPm hPd
  have hNcirc_le : ∀ θ h : ℝ, Ncirc θ h ≤ (2 * n : ℝ) := by
    intro θ h
    dsimp only [Ncirc]
    exact_mod_cast (lemniscate_line_roots_finite_and_card_le (by omega) hPm hPd θ h).2
  have hNcirc_zero : ∀ θ h : ℝ, R < |h| → Ncirc θ h = 0 := by
    intro θ h hh
    simp only [Ncirc, hR_empty θ h hh, Set.ncard_empty, Nat.cast_zero]
  have hNcirc_ofReal : ∀ θ h : ℝ,
      ENNReal.ofReal (Ncirc θ h) =
      (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞) := by
    intro θ h
    dsimp only [Ncirc]
    have hfin := (lemniscate_line_roots_finite_and_card_le (by omega) hPm hPd θ h).1
    rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, hfin.cast_ncard_eq]
  -- Integrability in h for every θ and inner integral formula
  have hint_h : ∀ θ : ℝ, Integrable (fun h => Ncirc θ h) volume := by
    intro θ
    have hmeas_sum : AEMeasurable (fun h : ℝ => ∑ p : Fin m × Fin n,
        (({t ∈ Ioo (lo p.1) (hi p.1) |
          (Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 t).im = h}).encard : ℝ≥0∞)) volume := by
      convert Finset.aemeasurable_sum (Finset.univ : Finset (Fin m × Fin n)) (fun p _ =>
          (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).1) using 1
      ext h
      rw [Finset.sum_apply]
    have hmeas_encard : AEMeasurable (fun h : ℝ =>
        (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).encard : ℝ≥0∞)) volume :=
      hmeas_sum.congr (Filter.EventuallyEq.symm (hline_ae θ))
    have hmeas_real : AEStronglyMeasurable (fun h => Ncirc θ h) volume := by
      have h1 : (fun h => Ncirc θ h) = fun h => (ENNReal.ofReal (Ncirc θ h)).toReal := by
        ext h; exact (ENNReal.toReal_ofReal (Nat.cast_nonneg _)).symm
      rw [h1]
      have h2 : AEMeasurable (fun h => ENNReal.ofReal (Ncirc θ h)) volume := by
        simpa [hNcirc_ofReal] using hmeas_encard
      exact h2.ennreal_toReal.aestronglyMeasurable
    refine Integrable.mono' ((integrable_indicator_iff (measurableSet_Icc (a := -R) (b := R))).mpr
      (integrableOn_const (C := (2 * n : ℝ)) (hs := measure_Icc_lt_top.ne))) hmeas_real (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases hh : h ∈ Icc (-R) R
    · rw [indicator_of_mem hh]; exact hNcirc_le θ h
    · rw [indicator_of_notMem hh]
      have habs : R < |h| := by
        rw [mem_Icc] at hh; push Not at hh
        by_cases h0 : 0 ≤ h
        · rw [abs_of_nonneg h0]; exact hh (by linarith)
        · rw [abs_of_neg (lt_of_not_ge h0)]
          by_contra hle; push Not at hle
          have := hh (by linarith); linarith
      rw [hNcirc_zero θ h habs]
  have hinner_lint : ∀ θ : ℝ,
      ENNReal.ofReal (∫ h : ℝ, Ncirc θ h) =
      ∑ p : Fin m × Fin n,
        ∫⁻ t in Ioo (lo p.1) (hi p.1),
          ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im| := by
    intro θ
    rw [ofReal_integral_eq_lintegral_ofReal (hint_h θ) (ae_of_all _ fun _ => Nat.cast_nonneg _)]
    simp_rw [hNcirc_ofReal]
    rw [lintegral_congr_ae (hline_ae θ)]
    rw [lintegral_finsetSum' (Finset.univ : Finset (Fin m × Fin n)) fun p _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).1]
    exact Finset.sum_congr rfl fun p _ =>
      (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).2
  -- Outer measurability and integrability on (0, pi)
  have houter_meas_term : ∀ p : Fin m × Fin n,
      AEMeasurable (fun θ : ℝ => ∫⁻ t in Ioo (lo p.1) (hi p.1),
        ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im|)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
    intro p
    have hcont : ContinuousOn (fun q : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((Ioo (0 : ℝ) Real.pi) ×ˢ (Ioo (lo p.1) (hi p.1))) := by
      refine ENNReal.continuous_ofReal.comp_continuousOn ?_
      refine continuous_abs.comp_continuousOn ?_
      refine Complex.continuous_im.comp_continuousOn ?_
      refine ContinuousOn.mul ?_ ((hγ'_cont p.1 p.2).comp continuousOn_snd fun q hq => hq.2)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).continuousOn
    have hprod : AEMeasurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal |(Complex.exp (-(q.1 : ℂ) * Complex.I) * γ' p.1 p.2 q.2).im|)
        ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo p.1) (hi p.1)))) := by
      have hrest : (volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (lo p.1) (hi p.1))) =
          volume.restrict ((Ioo (0 : ℝ) Real.pi) ×ˢ (Ioo (lo p.1) (hi p.1))) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hrest]
      exact hcont.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hprod.lintegral_prod_right'
  have houter_bound : ∀ θ : ℝ, 0 ≤ ∫ h : ℝ, Ncirc θ h ∧
      ∫ h : ℝ, Ncirc θ h ≤ (2 * n : ℝ) * (2 * R) := by
    intro θ
    refine ⟨integral_nonneg fun _ => Nat.cast_nonneg _, ?_⟩
    have hle : ∫ h : ℝ, Ncirc θ h ≤
        ∫ h : ℝ, (Icc (-R) R).indicator (fun _ => (2 * n : ℝ)) h := by
      refine integral_mono (hint_h θ)
        ((integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))) fun h => ?_
      by_cases hh : h ∈ Icc (-R) R
      · rw [indicator_of_mem hh]; exact hNcirc_le θ h
      · rw [indicator_of_notMem hh]
        have habs : R < |h| := by
          rw [mem_Icc] at hh; push Not at hh
          by_cases h0 : 0 ≤ h
          · rw [abs_of_nonneg h0]; exact hh (by linarith)
          · rw [abs_of_neg (lt_of_not_ge h0)]
            by_contra hle; push Not at hle
            have := hh (by linarith); linarith
        rw [hNcirc_zero θ h habs]
    calc ∫ h : ℝ, Ncirc θ h
        ≤ ∫ h : ℝ, (Icc (-R) R).indicator (fun _ => (2 * n : ℝ)) h := hle
      _ = (2 * n : ℝ) * (2 * R) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          ring
  have hint_θ : IntegrableOn (fun θ => ∫ h : ℝ, Ncirc θ h) (Ioo (0 : ℝ) Real.pi) volume := by
    have hmeas_sum : AEMeasurable (fun θ => ENNReal.ofReal (∫ h : ℝ, Ncirc θ h))
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      simp_rw [hinner_lint]
      convert Finset.aemeasurable_sum (Finset.univ : Finset (Fin m × Fin n)) (fun p _ =>
          houter_meas_term p) using 1
      ext θ
      rw [Finset.sum_apply]
    have hmeas_real : AEStronglyMeasurable (fun θ => ∫ h : ℝ, Ncirc θ h)
        (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
      have h1 : (fun θ => ∫ h : ℝ, Ncirc θ h) =
          fun θ => (ENNReal.ofReal (∫ h : ℝ, Ncirc θ h)).toReal := by
        ext θ; exact (ENNReal.toReal_ofReal (houter_bound θ).1).symm
      rw [h1]
      exact hmeas_sum.ennreal_toReal.aestronglyMeasurable
    refine Integrable.mono' (integrableOn_const (C := (2 * n : ℝ) * (2 * R))
      (hs := measure_Ioo_lt_top.ne)) hmeas_real (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (houter_bound θ).1]
    exact (houter_bound θ).2
  -- Combine outer integral with crofton_1d_curve and hhaus_eq
  have hofReal_eq : ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc θ h) =
      2 * Erdos114.lemniscateLength P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_θ (ae_of_all _ fun θ => (houter_bound θ).1)]
    simp_rw [hinner_lint]
    rw [lintegral_finsetSum' (Finset.univ : Finset (Fin m × Fin n)) fun p _ => houter_meas_term p]
    have hterm : ∀ p : Fin m × Fin n,
        (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ t in Ioo (lo p.1) (hi p.1),
          ENNReal.ofReal |(Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t).im|) =
        2 * ∫⁻ t in Ioo (lo p.1) (hi p.1), ENNReal.ofReal ‖γ' p.1 p.2 t‖ := by
      intro p
      have hc := crofton_1d_curve measurableSet_Ioo (hγ_deriv p.1 p.2) (hγ'_cont p.1 p.2)
      simp_rw [fun θ => (lintegral_encard_curve_proj measurableSet_Ioo (hγ_deriv p.1 p.2) θ).2] at hc
      exact hc
    simp_rw [hterm]
    rw [← Finset.mul_sum, hhaus_eq]
  -- Almost every height h is regular (no horizontal tangencies or critical points on the line)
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
      have hf'_cont : ContinuousOn f' (Ioo (lo p.1) (hi p.1)) :=
        Complex.continuous_im.comp_continuousOn
          (continuousOn_const.mul (hγ'_cont p.1 p.2))
      have hZ_meas : MeasurableSet Z := by
        have hclosed_sub : IsClosed ((Subtype.val : Ioo (lo p.1) (hi p.1) → ℝ) ⁻¹' (f' ⁻¹' {0})) := by
          have hcont_sub : Continuous (fun t : Ioo (lo p.1) (hi p.1) => f' t.1) :=
            hf'_cont.domRestrict
          exact isClosed_singleton.preimage hcont_sub
        obtain ⟨C, hC_closed, hC_eq⟩ := isClosed_induced_iff.mp hclosed_sub
        have hZ_eq : Z = Ioo (lo p.1) (hi p.1) ∩ C := by
          ext t
          simp only [Z, mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨ht, hft⟩
            refine ⟨ht, ?_⟩
            have hmem : (⟨t, ht⟩ : Ioo (lo p.1) (hi p.1)) ∈
                (Subtype.val : Ioo (lo p.1) (hi p.1) → ℝ) ⁻¹' C := by
              rw [hC_eq]; exact hft
            exact hmem
          · rintro ⟨ht, hCt⟩
            refine ⟨ht, ?_⟩
            have hmem : (⟨t, ht⟩ : Ioo (lo p.1) (hi p.1)) ∈
                (Subtype.val : Ioo (lo p.1) (hi p.1) → ℝ) ⁻¹' (f' ⁻¹' {0}) := by
              rw [← hC_eq]; exact hCt
            exact hmem
        rw [hZ_eq]
        exact measurableSet_Ioo.inter hC_closed.measurableSet
      have hf_deriv : ∀ t ∈ Ioo (lo p.1) (hi p.1), HasDerivAt f (f' t) t := by
        intro t ht
        have hd1 : HasDerivAt (fun s => Complex.exp (-(θ : ℂ) * Complex.I) * γ p.1 p.2 s)
            (Complex.exp (-(θ : ℂ) * Complex.I) * γ' p.1 p.2 t) t :=
          (hγ_deriv p.1 p.2 t ht).hasDerivAt.const_mul _
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd1
      obtain ⟨g, hg_meas, hg_ae, hg_int⟩ := area_formula_real hZ_meas
        (fun t ht => (hf_deriv t ht.1).hasDerivWithinAt)
        (fun t ht hne => absurd ht.2 hne)
      have hg_zero_int : ∫⁻ y, g y = 0 := by
        rw [hg_int]
        have h0 : ∀ t ∈ Z, ENNReal.ofReal |f' t| = 0 := by
          intro t ht
          have hft : f' t = 0 := ht.2
          rw [hft, abs_zero, ENNReal.ofReal_zero]
        rw [setLIntegral_congr_fun hZ_meas h0, lintegral_zero]
      have hg_zero_ae : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg_meas).mp hg_zero_int
      filter_upwards [hg_ae, hg_zero_ae] with h hgh hg0
      intro t ht hft hf't
      have hmem : t ∈ f ⁻¹' {h} ∩ Z := ⟨hft, ht, hf't⟩
      have hcard_zero : (f ⁻¹' {h} ∩ Z).encard = 0 := by
        have h1 : g h = 0 := hg0
        rw [hgh] at h1
        exact_mod_cast h1
      have hempty : f ⁻¹' {h} ∩ Z = ∅ := Set.encard_eq_zero.mp hcard_zero
      rw [hempty] at hmem
      exact hmem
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
  exact ⟨hint_h, hint_θ, hofReal_eq, hreg_ae⟩

-- Section 5: Upper semicontinuity of lemniscate length as r -> 1^+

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

private lemma dilated_poly_monic_and_deg {n : ℕ} {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {r : ℝ} (hr : 0 < r) :
    let Qr : ℂ[X] := C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)
    Qr.Monic ∧ Qr.natDegree = n := by
  intro Qr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrnC : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n hrC
  have hL_deg : (C (r : ℂ) * X : ℂ[X]).natDegree = 1 := Polynomial.natDegree_C_mul_X _ hrC
  have hL_lc : (C (r : ℂ) * X : ℂ[X]).leadingCoeff = (r : ℂ) := by
    rw [Polynomial.leadingCoeff, hL_deg]; simp
  have hcomp_deg : (Q.comp (C (r : ℂ) * X)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hQd, hL_deg, mul_one]
  have hcomp_lc : (Q.comp (C (r : ℂ) * X)).leadingCoeff = (r : ℂ) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero),
      hQm.leadingCoeff, one_mul, hL_lc, hQd]
  have hQr_deg : Qr.natDegree = n := by
    dsimp only [Qr]
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hrnC), hcomp_deg]
  have hQr_lc : Qr.leadingCoeff = 1 := by
    dsimp only [Qr]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, inv_mul_cancel₀ hrnC]
  exact ⟨hQr_lc, hQr_deg⟩

private lemma dilated_lemniscate_eval_iff {n : ℕ} {Q : ℂ[X]} {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖(C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval z‖ = 1 ↔
      Complex.normSq (Q.eval ((r : ℂ) * z)) - r ^ (2 * n) = 0 := by
  have hrn_pos : 0 < r ^ n := pow_pos hr n
  have heval : (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval z =
      ((r : ℂ) ^ n)⁻¹ * Q.eval ((r : ℂ) * z) := by
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  rw [heval, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  constructor
  · intro h
    have hnorm : ‖Q.eval ((r : ℂ) * z)‖ = r ^ n := by
      have h1 : (r ^ n) * ((r ^ n)⁻¹ * ‖Q.eval ((r : ℂ) * z)‖) = r ^ n * 1 :=
        congr_arg (fun t => r ^ n * t) h
      rwa [← mul_assoc, mul_inv_cancel₀ hrn_pos.ne', one_mul, mul_one] at h1
    rw [Complex.normSq_eq_norm_sq, hnorm, ← pow_mul, mul_comm n 2, sub_self]
  · intro h
    have hsq : ‖Q.eval ((r : ℂ) * z)‖ ^ 2 = (r ^ n) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← pow_mul, mul_comm n 2]
      linarith
    have hnorm : ‖Q.eval ((r : ℂ) * z)‖ = r ^ n := by
      nlinarith [norm_nonneg (Q.eval ((r : ℂ) * z)), hrn_pos.le]
    rw [hnorm, inv_mul_cancel₀ hrn_pos.ne']

private lemma uniform_dilated_root_bound {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) :
    ∃ R₀ > 0, ∀ r ∈ Icc (1 : ℝ) 2, ∀ θ h x : ℝ,
      ‖(C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      |x| ≤ R₀ ∧ |h| ≤ R₀ := by
  obtain ⟨R₀, hR₀_pos, hR₀_bound⟩ :=
    poly_norm_bound_of_eval_le hQm (by omega) ((2 : ℝ) ^ n) (by positivity)
  refine ⟨R₀, hR₀_pos, fun r hr θ h x hx => ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hns : Complex.normSq (Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)))) = r ^ (2 * n) := by
    have := (dilated_lemniscate_eval_iff hr_pos _).mp hx
    linarith
  have hnorm_Q : ‖Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I)))‖ ≤ 2 ^ n := by
    have hsq : ‖Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)))‖ ^ 2 = (r ^ n) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns, ← pow_mul, mul_comm n 2]
    have h1 : ‖Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)))‖ = r ^ n := by
      nlinarith [norm_nonneg (Q.eval ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I)))), pow_nonneg hr_pos.le n]
    rw [h1]
    exact pow_le_pow_left₀ hr_pos.le hr.2 n
  have hrz : ‖(r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ ≤ R₀ := hR₀_bound _ hnorm_Q
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    Complex.norm_exp_ofReal_mul_I, one_mul] at hrz
  have hxh : ‖(x : ℂ) + (h : ℂ) * Complex.I‖ ≤ R₀ := by
    nlinarith [hr.1, norm_nonneg ((x : ℂ) + (h : ℂ) * Complex.I)]
  have hx_le : |x| ≤ R₀ := by
    calc |x| = |((x : ℂ) + (h : ℂ) * Complex.I).re| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      _ ≤ R₀ := hxh
  have hh_le : |h| ≤ R₀ := by
    calc |h| = |((x : ℂ) + (h : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (h : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      _ ≤ R₀ := hxh
  exact ⟨hx_le, hh_le⟩

private lemma hasDerivAt_normSq_poly_line (n : ℕ) (Q : ℂ[X]) (θ h r x : ℝ) :
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z : ℝ → ℂ := fun t => (r : ℂ) * (u * ((t : ℂ) + (h : ℂ) * Complex.I))
    HasDerivAt (fun t : ℝ => Complex.normSq (Q.eval (z t)) - r ^ (2 * n))
      (2 * (starRingEnd ℂ (Q.eval (z x)) * Q.derivative.eval (z x) * ((r : ℂ) * u)).re) x := by
  intro u z
  have hz_deriv : HasDerivAt z ((r : ℂ) * u) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const ((h : ℂ) * Complex.I)
    have h2 : HasDerivAt (fun t : ℝ => ((r : ℂ) * u) * ((t : ℂ) + (h : ℂ) * Complex.I))
        ((r : ℂ) * u * 1) x := h1.const_mul ((r : ℂ) * u)
    simpa [z, mul_assoc] using h2
  have hQ_deriv : HasDerivAt (fun t : ℝ => Q.eval (z t))
      (Q.derivative.eval (z x) * ((r : ℂ) * u)) x :=
    (Q.hasDerivAt (z x)).comp x hz_deriv
  have hre : HasDerivAt (fun t : ℝ => (Q.eval (z t)).re)
      (Q.derivative.eval (z x) * ((r : ℂ) * u)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hQ_deriv
  have him : HasDerivAt (fun t : ℝ => (Q.eval (z t)).im)
      (Q.derivative.eval (z x) * ((r : ℂ) * u)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hQ_deriv
  have hns : HasDerivAt (fun t : ℝ => Complex.normSq (Q.eval (z t)))
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).re * (Q.eval (z x)).re +
        (Q.eval (z x)).re * (Q.derivative.eval (z x) * ((r : ℂ) * u)).re +
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).im * (Q.eval (z x)).im +
        (Q.eval (z x)).im * (Q.derivative.eval (z x) * ((r : ℂ) * u)).im)) x := by
    have heq : (fun t : ℝ => Complex.normSq (Q.eval (z t))) =
        (fun t : ℝ => (Q.eval (z t)).re * (Q.eval (z t)).re +
          (Q.eval (z t)).im * (Q.eval (z t)).im) := by
      ext t; rfl
    rw [heq]
    exact (hre.mul hre).add (him.mul him)
  have hsub := hns.sub_const (r ^ (2 * n))
  have hd_eq :
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).re * (Q.eval (z x)).re +
        (Q.eval (z x)).re * (Q.derivative.eval (z x) * ((r : ℂ) * u)).re +
      ((Q.derivative.eval (z x) * ((r : ℂ) * u)).im * (Q.eval (z x)).im +
        (Q.eval (z x)).im * (Q.derivative.eval (z x) * ((r : ℂ) * u)).im)) =
      2 * (starRingEnd ℂ (Q.eval (z x)) * Q.derivative.eval (z x) * ((r : ℂ) * u)).re := by
    simp only [mul_assoc, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rwa [hd_eq] at hsub

private lemma eventually_ncard_le_at_regular_line {n : ℕ} (hn : 1 ≤ n) {Q : ℂ[X]}
    (hQm : Q.Monic) (hQd : Q.natDegree = n) {R₀ : ℝ}
    (hR₀ : ∀ r ∈ Icc (1 : ℝ) 2, ∀ θ h x : ℝ,
      ‖(C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)).eval
        (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      |x| ≤ R₀ ∧ |h| ≤ R₀)
    (θ h : ℝ) {rseq : ℕ → ℝ} (hr_tend : Tendsto rseq atTop (nhds 1))
    (hr_mem : ∀ k, rseq k ∈ Icc (1 : ℝ) 2)
    (hreg : ∀ x : ℝ,
      ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1 →
      (starRingEnd ℂ (Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))) *
        Q.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I)).re ≠ 0) :
    ∀ᶠ k in atTop,
      ({x : ℝ | ‖(C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)).eval
        (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard ≤
      ({x : ℝ | ‖Q.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard := by
  classical
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let S₁ : Set ℝ := {x : ℝ | ‖Q.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
  have hS₁_fin : S₁.Finite := (lemniscate_line_roots_finite_and_card_le hn hQm hQd θ h).1
  let z : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * (u * ((p.2 : ℂ) + (h : ℂ) * Complex.I))
  let F : ℝ × ℝ → ℝ := fun p => Complex.normSq (Q.eval (z p)) - p.1 ^ (2 * n)
  let Fx : ℝ × ℝ → ℝ := fun p =>
    2 * (starRingEnd ℂ (Q.eval (z p)) * Q.derivative.eval (z p) * ((p.1 : ℂ) * u)).re
  have hz_cont : Continuous z := by
    have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => (p.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
    exact h1.mul (continuous_const.mul (h2.add continuous_const))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun p : ℝ × ℝ => Complex.normSq (Q.eval (z p))) :=
      Complex.continuous_normSq.comp (Q.continuous.comp hz_cont)
    exact h1.sub (continuous_fst.pow (2 * n))
  have hFx_cont : Continuous Fx := by
    have h1 : Continuous (fun p : ℝ × ℝ => starRingEnd ℂ (Q.eval (z p))) :=
      Complex.continuous_conj.comp (Q.continuous.comp hz_cont)
    have h2 : Continuous (fun p : ℝ × ℝ => Q.derivative.eval (z p)) :=
      Q.derivative.continuous.comp hz_cont
    have h3 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * u) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
    exact continuous_const.mul (Complex.continuous_re.comp ((h1.mul h2).mul h3))
  -- For each a in S₁, get a small radius δ a > 0 where Fx ≠ 0
  have hδ_ex : ∀ a : ℝ, ∃ δ > 0, a ∈ S₁ →
      ∀ r x : ℝ, |r - 1| < δ → |x - a| < δ → Fx (r, x) ≠ 0 := by
    intro a
    by_cases ha : a ∈ S₁
    · have hFx_ne : Fx (1, a) ≠ 0 := by
        have h1 := hreg a ha
        simp only [Fx, z, Complex.ofReal_one, one_mul]
        exact mul_ne_zero two_ne_zero h1
      have hopen : IsOpen {p : ℝ × ℝ | Fx p ≠ 0} :=
        isOpen_ne.preimage hFx_cont
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (1, a) hFx_ne
      refine ⟨δ, hδ_pos, fun _ r x hr hx => hball ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hr, by simpa [Real.dist_eq] using hx⟩
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ hδ_pos hδ_ne using hδ_ex
  let U : Set ℝ := ⋃ a ∈ hS₁_fin.toFinset, Ioo (a - δ a) (a + δ a)
  have hU_open : IsOpen U := isOpen_biUnion fun a _ => isOpen_Ioo
  let K : Set ℝ := Icc (-R₀) R₀ \ U
  have hK_comp : IsCompact K := isCompact_Icc.diff hU_open
  -- Eventually F (rseq k, x) ≠ 0 for all x in K
  have hK_ev : ∀ᶠ k in atTop, ∀ x ∈ K, F (rseq k, x) ≠ 0 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∀ m : ℕ, ∃ k ≥ m, ∃ x ∈ K, F (rseq k, x) = 0 := by
      intro m
      obtain ⟨k, hk, hx⟩ := Filter.frequently_atTop.mp hnot m
      push Not at hx
      exact ⟨k, hk, hx⟩
    choose kseq hk_ge xseq hx_mem hx_zero using hfreq
    have hrk_tend : Tendsto (fun m => rseq (kseq m)) atTop (nhds 1) :=
      hr_tend.comp (tendsto_atTop_mono hk_ge tendsto_id)
    obtain ⟨x₀, hx₀_K, φ, hφ_mono, hxφ_tend⟩ := hK_comp.tendsto_subseq hx_mem
    have hp_tend : Tendsto (fun j => (rseq (kseq (φ j)), xseq (φ j))) atTop (nhds (1, x₀)) :=
      (hrk_tend.comp hφ_mono.tendsto_atTop).prodMk_nhds hxφ_tend
    have hF_tend : Tendsto (fun j => F (rseq (kseq (φ j)), xseq (φ j))) atTop (nhds (F (1, x₀))) :=
      (hF_cont.tendsto (1, x₀)).comp hp_tend
    have hF_zero : F (1, x₀) = 0 := by
      have h0 : (fun j => F (rseq (kseq (φ j)), xseq (φ j))) = fun _ => (0 : ℝ) := by
        ext j; exact hx_zero (φ j)
      rw [h0] at hF_tend
      exact tendsto_nhds_unique hF_tend tendsto_const_nhds
    have hx₀_S₁ : x₀ ∈ S₁ := by
      have h1 : Complex.normSq (Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I))) = 1 := by
        have := hF_zero
        simp only [F, z, Complex.ofReal_one, one_mul, one_pow] at this
        linarith
      have h2 : ‖Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I))‖ ^ 2 = 1 := by
        rwa [← Complex.normSq_eq_norm_sq]
      show ‖Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I))‖ = 1
      nlinarith [norm_nonneg (Q.eval (u * ((x₀ : ℂ) + (h : ℂ) * Complex.I)))]
    have hx₀_U : x₀ ∈ U := by
      refine mem_biUnion (hS₁_fin.mem_toFinset.mpr hx₀_S₁) ?_
      exact ⟨by linarith [hδ_pos x₀], by linarith [hδ_pos x₀]⟩
    exact hx₀_K.2 hx₀_U
  -- Eventually |rseq k - 1| < δ a for all a in S₁
  have hδ_ev : ∀ᶠ k in atTop, ∀ a ∈ hS₁_fin.toFinset, |rseq k - 1| < δ a := by
    rw [Finset.eventually_all]
    intro a _
    have hmem : Ioo (1 - δ a) (1 + δ a) ∈ nhds (1 : ℝ) :=
      Ioo_mem_nhds (by linarith [hδ_pos a]) (by linarith [hδ_pos a])
    filter_upwards [hr_tend.eventually hmem] with k hk
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  filter_upwards [hK_ev, hδ_ev] with k hKk hδk
  set Sk : Set ℝ := {x : ℝ | ‖(C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)).eval
    (u * ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}
  have hrk_pos : 0 < rseq k := lt_of_lt_of_le zero_lt_one (hr_mem k).1
  have hSk_in_U : ∀ x ∈ Sk, ∃ a ∈ hS₁_fin.toFinset, x ∈ Ioo (a - δ a) (a + δ a) := by
    intro x hx
    have hx_R₀ : x ∈ Icc (-R₀) R₀ := abs_le.mp (hR₀ (rseq k) (hr_mem k) θ h x hx).1
    have hFx0 : F (rseq k, x) = 0 := (dilated_lemniscate_eval_iff hrk_pos _).mp hx
    have hx_not_K : x ∉ K := fun hxK => hKk x hxK hFx0
    have hx_U : x ∈ U := by
      by_contra hnotU; exact hx_not_K ⟨hx_R₀, hnotU⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx_U
    exact ⟨a, ha, hxa⟩
  let φ : ℝ → ℝ := fun x =>
    if hx : x ∈ Sk then (hSk_in_U x hx).choose else 0
  have hφ_mem : ∀ x ∈ Sk, φ x ∈ S₁ := by
    intro x hx
    simp only [φ, dif_pos hx]
    exact hS₁_fin.mem_toFinset.mp (hSk_in_U x hx).choose_spec.1
  have hφ_ball : ∀ x ∈ Sk, |x - φ x| < δ (φ x) := by
    intro x hx
    simp only [φ, dif_pos hx]
    have hIoo := (hSk_in_U x hx).choose_spec.2
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
  have hφ_inj : InjOn φ Sk := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    set a := φ x₁
    have ha_S₁ : a ∈ S₁ := hφ_mem x₁ hx₁
    have ha_fin : a ∈ hS₁_fin.toFinset := hS₁_fin.mem_toFinset.mpr ha_S₁
    have h1_ball : |x₁ - a| < δ a := hφ_ball x₁ hx₁
    have h2_ball : |x₂ - a| < δ a := by
      have := hφ_ball x₂ hx₂; rwa [← heq] at this
    have hF1 : F (rseq k, x₁) = 0 := (dilated_lemniscate_eval_iff hrk_pos _).mp hx₁
    have hF2 : F (rseq k, x₂) = 0 := (dilated_lemniscate_eval_iff hrk_pos _).mp hx₂
    have hrolle : ∀ y₁ y₂ : ℝ, y₁ < y₂ → |y₁ - a| < δ a → |y₂ - a| < δ a →
        F (rseq k, y₁) = 0 → F (rseq k, y₂) = 0 → False := by
      intro y₁ y₂ hlt hy₁ hy₂ hFy₁ hFy₂
      have hcont_y : ContinuousOn (fun t : ℝ => F (rseq k, t)) (Icc y₁ y₂) :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hlt hcont_y (hFy₁.trans hFy₂.symm)
      have hderiv_c : HasDerivAt (fun t : ℝ => F (rseq k, t)) (Fx (rseq k, c)) c :=
        hasDerivAt_normSq_poly_line n Q θ h (rseq k) c
      have hFxc : Fx (rseq k, c) = 0 := hderiv_c.deriv.symm.trans hc_deriv
      have hc_ball : |c - a| < δ a := by
        rw [abs_sub_lt_iff] at hy₁ hy₂ ⊢
        exact ⟨by linarith [hc_mem.2, hy₂.1], by linarith [hc_mem.1, hy₁.2]⟩
      exact hδ_ne a ha_S₁ (rseq k) c (hδk a ha_fin) hc_ball hFxc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hrolle x₁ x₂ hlt h1_ball h2_ball hF1 hF2
    · exact hrolle x₂ x₁ hgt h2_ball h1_ball hF2 hF1
  calc Sk.ncard = (φ '' Sk).ncard := (hφ_inj.ncard_image).symm
    _ ≤ S₁.ncard := Set.ncard_le_ncard (by rintro _ ⟨x, hx, rfl⟩; exact hφ_mem x hx) hS₁_fin

theorem main_H2 :
    ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
      (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
      Filter.liminf (fun r : ℝ =>
        Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)))
        (nhdsWithin 1 (Set.Ioi 1)) ≤
      Erdos114.lemniscateLength Q := by
  intro n hn Q hQm hQd _hcrit
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let rseq : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have hr_gt_one : ∀ k : ℕ, 1 < rseq k := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp only [rseq]
    linarith
  have hr_mem : ∀ k : ℕ, rseq k ∈ Icc (1 : ℝ) 2 := by
    intro k
    refine ⟨(hr_gt_one k).le, ?_⟩
    dsimp only [rseq]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hr_tend : Tendsto rseq atTop (nhds 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [rseq] using tendsto_const_nhds.add h0
  have hr_tend_within : Tendsto rseq atTop (nhdsWithin 1 (Set.Ioi 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rseq hr_tend
      (Eventually.of_forall hr_gt_one)
  -- Reduce liminf along nhdsWithin 1 (Ioi 1) to limsup along rseq
  let L : ℝ → ℝ≥0∞ := fun r =>
    Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X))
  have hliminf_le_seq : Filter.liminf L (nhdsWithin 1 (Set.Ioi 1)) ≤
      Filter.liminf (fun k => L (rseq k)) atTop := by
    rw [Filter.liminf_eq, Filter.liminf_eq]
    exact sSup_le_sSup fun a ha => hr_tend_within.eventually ha
  have hseq_le_limsup : Filter.liminf (fun k => L (rseq k)) atTop ≤
      Filter.limsup (fun k => L (rseq k)) atTop :=
    Filter.liminf_le_limsup
  refine le_trans (le_trans hliminf_le_seq hseq_le_limsup) ?_
  -- Apply Crofton identity to Q and Q_r (rseq k)
  let Ncirc : ℂ[X] → ℝ → ℝ → ℝ := fun P θ h =>
    (({x : ℝ | ‖P.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard : ℝ)
  have hcroft_Q := crofton_lemniscate_eq_hausdorff hn2 hQm hQd
  have hcroft_Qr : ∀ k : ℕ,
      let Qk := C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)
      (∀ θ : ℝ, Integrable (fun h => Ncirc Qk θ h) volume) ∧
      IntegrableOn (fun θ => ∫ h : ℝ, Ncirc Qk θ h) (Ioo (0 : ℝ) Real.pi) volume ∧
      ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc Qk θ h) =
        2 * L (rseq k) := by
    intro k
    have hrk_pos : 0 < rseq k := lt_of_lt_of_le zero_lt_one (hr_mem k).1
    obtain ⟨hQkm, hQkd⟩ := dilated_poly_monic_and_deg hQm hQd hrk_pos
    have hc := crofton_lemniscate_eq_hausdorff hn2 hQkm hQkd
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  -- Rewrite L P as double lintegral with factor (2 : ENNReal)⁻¹
  have hL_eq_lint : ∀ {P : ℂ[X]},
      (∀ θ : ℝ, Integrable (fun h => Ncirc P θ h) volume) →
      IntegrableOn (fun θ => ∫ h : ℝ, Ncirc P θ h) (Ioo (0 : ℝ) Real.pi) volume →
      ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc P θ h) =
        2 * Erdos114.lemniscateLength P →
      Erdos114.lemniscateLength P =
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc P θ h) := by
    intro P hint_h hint_θ hof
    have hnn_h : ∀ θ : ℝ, 0 ≤ᵐ[volume] fun h => Ncirc P θ h :=
      fun θ => ae_of_all _ fun h => Nat.cast_nonneg _
    have hnn_θ : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] fun θ => ∫ h : ℝ, Ncirc P θ h :=
      ae_of_all _ fun θ => integral_nonneg fun h => Nat.cast_nonneg _
    have hdouble : ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, Ncirc P θ h) =
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, ENNReal.ofReal (Ncirc P θ h) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_θ hnn_θ]
      refine lintegral_congr fun θ => ?_
      exact ofReal_integral_eq_lintegral_ofReal (hint_h θ) (hnn_h θ)
    have h2 : (2 : ℝ≥0∞)⁻¹ * (2 * Erdos114.lemniscateLength P) = Erdos114.lemniscateLength P := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [← h2, ← hof, hdouble, ← lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num)]
    refine lintegral_congr fun θ => ?_
    exact (lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num)).symm
  -- Uniform root bound for r in [1, 2]
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := uniform_dilated_root_bound hn1 hQm hQd
  -- Inner reverse Fatou for every θ
  let g_in : ℝ → ℝ≥0∞ := (Icc (-R₀) R₀).indicator (fun _ => ((2 * n : ℕ) : ℝ≥0∞))
  have hg_in_int : ∫⁻ h : ℝ, g_in h ≠ ⊤ := by
    have heq : ∫⁻ h : ℝ, g_in h = ((2 * n : ℕ) : ℝ≥0∞) * volume (Icc (-R₀) R₀) := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    rw [heq, Real.volume_Icc]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * n)) ENNReal.ofReal_ne_top
  have hpt_dom : ∀ k : ℕ, ∀ θ h : ℝ,
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h) ≤ g_in h := by
    intro k θ h
    set Qk := C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)
    by_cases hh : |h| ≤ R₀
    · have hmem : h ∈ Icc (-R₀) R₀ := abs_le.mp hh
      simp only [g_in, indicator_of_mem hmem]
      have hrk_pos : 0 < rseq k := lt_of_lt_of_le zero_lt_one (hr_mem k).1
      obtain ⟨hQkm, hQkd⟩ := dilated_poly_monic_and_deg hQm hQd hrk_pos
      have hcard : ({x : ℝ | ‖Qk.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1}).ncard ≤ 2 * n :=
        (lemniscate_line_roots_finite_and_card_le hn1 hQkm hQkd θ h).2
      have h1 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Qk θ h) ≤ ENNReal.ofReal (Ncirc Qk θ h) := by
        calc (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Qk θ h)
            ≤ 1 * ENNReal.ofReal (Ncirc Qk θ h) := by
              gcongr; exact ENNReal.inv_le_one.mpr (by norm_num)
          _ = ENNReal.ofReal (Ncirc Qk θ h) := one_mul _
      have h2 : ENNReal.ofReal (Ncirc Qk θ h) ≤ ((2 * n : ℕ) : ℝ≥0∞) := by
        dsimp only [Ncirc]
        rw [ENNReal.ofReal_natCast]
        exact Nat.cast_le.mpr hcard
      exact le_trans h1 h2
    · have hempty : {x : ℝ | ‖Qk.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))‖ = 1} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx
        exact hh (hR₀ (rseq k) (hr_mem k) θ h x hx).2
      simp [Ncirc, hempty]
  have hinner_le : ∀ θ : ℝ,
      Filter.limsup (fun k => ∫⁻ h : ℝ,
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) atTop ≤
      ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Q θ h) := by
    intro θ
    have hmeas_k : ∀ k : ℕ, AEMeasurable (fun h : ℝ =>
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) volume := by
      intro k
      exact aemeasurable_const.mul
        ((hcroft_Qr k).1 θ).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hdom_k : ∀ k : ℕ, (fun h : ℝ =>
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) ≤ᵐ[volume] g_in :=
      fun k => ae_of_all _ fun h => hpt_dom k θ h
    have hfatou := limsup_lintegral_le_ae g_in hmeas_k hdom_k hg_in_int
    refine le_trans hfatou (lintegral_mono_ae ?_)
    filter_upwards [hcroft_Q.2.2.2 θ] with h hreg
    have hev := eventually_ncard_le_at_regular_line hn1 hQm hQd hR₀ θ h hr_tend hr_mem hreg
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with k hk
    gcongr
    dsimp only [Ncirc]
    exact Nat.cast_le.mpr hk
  -- Outer reverse Fatou on Ioo 0 pi
  let G_out : ℝ → ℝ≥0∞ := fun _ => ∫⁻ h : ℝ, g_in h
  have hG_out_int : ∫⁻ θ in Ioo (0 : ℝ) Real.pi, G_out θ ≠ ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top hg_in_int measure_Ioo_lt_top.ne
  have hmeas_out : ∀ k : ℕ, AEMeasurable (fun θ : ℝ =>
      ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h))
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
    intro k
    have heq : (fun θ : ℝ => ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
          (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) =
        (fun θ : ℝ => (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
          (∫ h : ℝ, Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) := by
      ext θ
      rw [lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by norm_num),
        ← ofReal_integral_eq_lintegral_ofReal ((hcroft_Qr k).1 θ)
          (ae_of_all _ fun h => Nat.cast_nonneg _)]
    rw [heq]
    exact aemeasurable_const.mul (hcroft_Qr k).2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdom_out : ∀ k : ℕ, (fun θ : ℝ =>
      ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h)) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] G_out :=
    fun k => ae_of_all _ fun θ => lintegral_mono fun h => hpt_dom k θ h
  have hL_seq_eq : (fun k => L (rseq k)) = fun k =>
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (Ncirc (C ((rseq k : ℂ) ^ n)⁻¹ * Q.comp (C (rseq k : ℂ) * X)) θ h) := by
    ext k
    exact hL_eq_lint (hcroft_Qr k).1 (hcroft_Qr k).2.1 (hcroft_Qr k).2.2
  have hL_Q_eq : Erdos114.lemniscateLength Q =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Ncirc Q θ h) :=
    hL_eq_lint hcroft_Q.1 hcroft_Q.2.1 hcroft_Q.2.2.1
  rw [hL_seq_eq, hL_Q_eq]
  exact le_trans (limsup_lintegral_le_ae G_out hmeas_out hdom_out hG_out_int)
    (lintegral_mono hinner_le)

end
end OMA.Erdos114CroftonLemniscate

theorem omp2 :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.Erdos114CroftonLemniscate.main_H2

end OMAOuterCase2


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.main OMAOuterCase1.omp1 OMAOuterCase2.omp2
