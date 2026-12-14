import OMAReductions.R_oeis_a243366_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Proof of `oeis-a243366.R1.H2` (Fixed-column analytic transfer for the cubic germ)

We prove `OMA.R_oeis_a243366_R1.H2` via:
1. A global contraction mapping on `|x| ≤ 0.265` constructing the analytic third branch `v(x) = u(x) + 1`,
   giving the global factorization `P₀(x, y) = -(1 - w₃(x) y)(1 + p₁(x) y + p₀(x) y²)`.
2. Explicit triangle-inequality bounds proving `Re(Φ(x)) > 0` everywhere on `|x| ≤ 0.265`, where
   `Δ₂(x) = (1 - x/r) Φ(x)`, yielding a global explicit formula for `Y₀(x)` on the slit disk
   `D(0, 0.265) \ [r, 0.265)`.
3. Linear-in-`u` recursive extraction of every column `Y_k(x)` and its Laurent/Puiseux expansion in
   `t(x) = √(1 - x/r)` near `r`, with leading coefficient `L_k = B · C_{k-1} · β^k / 2^{2k-1}`.
4. Cauchy circle bounds on `|x| = r (m + 1) / (m + 2)` (applied to `E₀''`, `E₁'`, and `E_k` for
   `k ≥ 2`) proving `r^n [x^n] E_k(x) = o(n^{k - 3/2})`, combined with `Stirling.tendsto_stirlingSeq_sqrt_pi`.
-/

namespace A243366Transfer

open Complex Filter Topology MeasureTheory PowerSeries
open scoped Real

/-! ## Section 1: Global contraction `v(x)` on `|x| ≤ R₀ = 265 / 1000` -/

private noncomputable abbrev R0 : ℝ := 265 / 1000
private noncomputable abbrev Mv : ℝ := 3 / 20

private lemma R0_pos : (0 : ℝ) < R0 := by norm_num [R0]
private lemma Mv_pos : (0 : ℝ) < Mv := by norm_num [Mv]

/-- Denominator polynomial of the `v = u + 1` fixed-point equation. -/
private def denV (x : ℂ) : ℂ := 1 + x - x ^ 2 + x ^ 3 - 2 * x ^ 4

/-- Contraction map for `v(x) = u(x) + 1`. -/
private noncomputable def Fv (x v : ℂ) : ℂ :=
  (-(x ^ 2 + x ^ 4) + (x + 2 * x ^ 3 - x ^ 4) * v ^ 2 - x ^ 3 * v ^ 3) / denV x

private lemma norm_denV_ge {x : ℂ} (hx : ‖x‖ ≤ R0) : (63 / 100 : ℝ) ≤ ‖denV x‖ := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have h1 : ‖x - x ^ 2 + x ^ 3 - 2 * x ^ 4‖ ≤ ‖x‖ + ‖x‖ ^ 2 + ‖x‖ ^ 3 + 2 * ‖x‖ ^ 4 := by
    calc ‖x - x ^ 2 + x ^ 3 - 2 * x ^ 4‖
        ≤ ‖x - x ^ 2 + x ^ 3‖ + ‖2 * x ^ 4‖ := norm_sub_le _ _
      _ ≤ ‖x - x ^ 2‖ + ‖x ^ 3‖ + ‖2 * x ^ 4‖ := by linarith [norm_add_le (x - x ^ 2) (x ^ 3)]
      _ ≤ ‖x‖ + ‖x ^ 2‖ + ‖x ^ 3‖ + ‖2 * x ^ 4‖ := by linarith [norm_sub_le x (x ^ 2)]
      _ = ‖x‖ + ‖x‖ ^ 2 + ‖x‖ ^ 3 + 2 * ‖x‖ ^ 4 := by
        simp [norm_pow]
  have h2 : ‖x‖ + ‖x‖ ^ 2 + ‖x‖ ^ 3 + 2 * ‖x‖ ^ 4 ≤ R0 + R0 ^ 2 + R0 ^ 3 + 2 * R0 ^ 4 := by
    gcongr
  have h3 : R0 + R0 ^ 2 + R0 ^ 3 + 2 * R0 ^ 4 ≤ 37 / 100 := by norm_num [R0]
  have hrev : ‖(1 : ℂ)‖ - ‖-(x - x ^ 2 + x ^ 3 - 2 * x ^ 4)‖ ≤
      ‖(1 : ℂ) - -(x - x ^ 2 + x ^ 3 - 2 * x ^ 4)‖ := norm_sub_norm_le _ _
  have heq : (1 : ℂ) - -(x - x ^ 2 + x ^ 3 - 2 * x ^ 4) = denV x := by unfold denV; ring
  rw [heq, norm_one, norm_neg] at hrev
  have h13 : ‖x - x ^ 2 + x ^ 3 - 2 * x ^ 4‖ ≤ 37 / 100 := (h1.trans h2).trans h3
  linarith

private lemma denV_ne_zero {x : ℂ} (hx : ‖x‖ ≤ R0) : denV x ≠ 0 := by
  intro h0
  have := norm_denV_ge hx
  rw [h0, norm_zero] at this
  norm_num at this

private lemma norm_Fv_le {x v : ℂ} (hx : ‖x‖ ≤ R0) (hv : ‖v‖ ≤ Mv) : ‖Fv x v‖ ≤ Mv := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hden := norm_denV_ge hx
  have hnum : ‖-(x ^ 2 + x ^ 4) + (x + 2 * x ^ 3 - x ^ 4) * v ^ 2 - x ^ 3 * v ^ 3‖ ≤
      (R0 ^ 2 + R0 ^ 4) + (R0 + 2 * R0 ^ 3 + R0 ^ 4) * Mv ^ 2 + R0 ^ 3 * Mv ^ 3 := by
    have ha : ‖-(x ^ 2 + x ^ 4)‖ ≤ R0 ^ 2 + R0 ^ 4 := by
      rw [norm_neg]
      calc ‖x ^ 2 + x ^ 4‖ ≤ ‖x ^ 2‖ + ‖x ^ 4‖ := norm_add_le _ _
        _ = ‖x‖ ^ 2 + ‖x‖ ^ 4 := by simp [norm_pow]
        _ ≤ R0 ^ 2 + R0 ^ 4 := by gcongr
    have hb : ‖(x + 2 * x ^ 3 - x ^ 4) * v ^ 2‖ ≤ (R0 + 2 * R0 ^ 3 + R0 ^ 4) * Mv ^ 2 := by
      rw [norm_mul, norm_pow]
      have h1 : ‖x + 2 * x ^ 3 - x ^ 4‖ ≤ R0 + 2 * R0 ^ 3 + R0 ^ 4 := by
        calc ‖x + 2 * x ^ 3 - x ^ 4‖
            ≤ ‖x + 2 * x ^ 3‖ + ‖x ^ 4‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + ‖2 * x ^ 3‖ + ‖x ^ 4‖ := by linarith [norm_add_le x (2 * x ^ 3)]
          _ = ‖x‖ + 2 * ‖x‖ ^ 3 + ‖x‖ ^ 4 := by simp [norm_pow]
          _ ≤ R0 + 2 * R0 ^ 3 + R0 ^ 4 := by gcongr
      gcongr
    have hc : ‖x ^ 3 * v ^ 3‖ ≤ R0 ^ 3 * Mv ^ 3 := by
      rw [norm_mul, norm_pow, norm_pow]; gcongr
    calc ‖-(x ^ 2 + x ^ 4) + (x + 2 * x ^ 3 - x ^ 4) * v ^ 2 - x ^ 3 * v ^ 3‖
        ≤ ‖-(x ^ 2 + x ^ 4) + (x + 2 * x ^ 3 - x ^ 4) * v ^ 2‖ + ‖x ^ 3 * v ^ 3‖ := norm_sub_le _ _
      _ ≤ ‖-(x ^ 2 + x ^ 4)‖ + ‖(x + 2 * x ^ 3 - x ^ 4) * v ^ 2‖ + ‖x ^ 3 * v ^ 3‖ := by
        linarith [norm_add_le (-(x ^ 2 + x ^ 4)) ((x + 2 * x ^ 3 - x ^ 4) * v ^ 2)]
      _ ≤ _ := by linarith
  rw [Fv, norm_div, div_le_iff₀ (by linarith)]
  have hconst : (R0 ^ 2 + R0 ^ 4) + (R0 + 2 * R0 ^ 3 + R0 ^ 4) * Mv ^ 2 + R0 ^ 3 * Mv ^ 3 ≤
      Mv * (63 / 100) := by norm_num [R0, Mv]
  have hden_mul : Mv * (63 / 100) ≤ Mv * ‖denV x‖ := by
    have := Mv_pos; nlinarith
  exact (hnum.trans hconst).trans hden_mul

private lemma norm_Fv_sub_le {x v₁ v₂ : ℂ} (hx : ‖x‖ ≤ R0) (hv₁ : ‖v₁‖ ≤ Mv) (hv₂ : ‖v₂‖ ≤ Mv) :
    ‖Fv x v₁ - Fv x v₂‖ ≤ (1 / 5 : ℝ) * ‖v₁ - v₂‖ := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hv₁0 : 0 ≤ ‖v₁‖ := norm_nonneg v₁
  have hv₂0 : 0 ≤ ‖v₂‖ := norm_nonneg v₂
  have hden := norm_denV_ge hx
  have hdiff : Fv x v₁ - Fv x v₂ =
      ((x + 2 * x ^ 3 - x ^ 4) * (v₁ + v₂) - x ^ 3 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)) *
        (v₁ - v₂) / denV x := by
    unfold Fv; ring
  rw [hdiff, norm_div, norm_mul]
  have hfac : ‖(x + 2 * x ^ 3 - x ^ 4) * (v₁ + v₂) - x ^ 3 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)‖ ≤
      (R0 + 2 * R0 ^ 3 + R0 ^ 4) * (2 * Mv) + R0 ^ 3 * (3 * Mv ^ 2) := by
    have ha : ‖x + 2 * x ^ 3 - x ^ 4‖ ≤ R0 + 2 * R0 ^ 3 + R0 ^ 4 := by
      calc ‖x + 2 * x ^ 3 - x ^ 4‖
          ≤ ‖x + 2 * x ^ 3‖ + ‖x ^ 4‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖2 * x ^ 3‖ + ‖x ^ 4‖ := by linarith [norm_add_le x (2 * x ^ 3)]
        _ = ‖x‖ + 2 * ‖x‖ ^ 3 + ‖x‖ ^ 4 := by simp [norm_pow]
        _ ≤ R0 + 2 * R0 ^ 3 + R0 ^ 4 := by gcongr
    have hb : ‖v₁ + v₂‖ ≤ 2 * Mv := by
      calc ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le _ _
        _ ≤ 2 * Mv := by linarith
    have hc : ‖v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2‖ ≤ 3 * Mv ^ 2 := by
      calc ‖v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2‖
          ≤ ‖v₁ ^ 2 + v₁ * v₂‖ + ‖v₂ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖v₁ ^ 2‖ + ‖v₁ * v₂‖ + ‖v₂ ^ 2‖ := by linarith [norm_add_le (v₁ ^ 2) (v₁ * v₂)]
        _ = ‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2 := by simp [norm_pow]
        _ ≤ Mv ^ 2 + Mv * Mv + Mv ^ 2 := by gcongr
        _ = 3 * Mv ^ 2 := by ring
    calc ‖(x + 2 * x ^ 3 - x ^ 4) * (v₁ + v₂) - x ^ 3 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)‖
        ≤ ‖(x + 2 * x ^ 3 - x ^ 4) * (v₁ + v₂)‖ + ‖x ^ 3 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2)‖ :=
          norm_sub_le _ _
      _ = ‖x + 2 * x ^ 3 - x ^ 4‖ * ‖v₁ + v₂‖ + ‖x‖ ^ 3 * ‖v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2‖ := by
          simp [norm_pow]
      _ ≤ (R0 + 2 * R0 ^ 3 + R0 ^ 4) * (2 * Mv) + R0 ^ 3 * (3 * Mv ^ 2) := by gcongr
  have hconst : (R0 + 2 * R0 ^ 3 + R0 ^ 4) * (2 * Mv) + R0 ^ 3 * (3 * Mv ^ 2) ≤
      (1 / 5 : ℝ) * (63 / 100) := by norm_num [R0, Mv]
  rw [div_le_iff₀ (by linarith)]
  have hmul := mul_le_mul_of_nonneg_right (hfac.trans hconst) (norm_nonneg (v₁ - v₂))
  nlinarith [norm_nonneg (v₁ - v₂)]

private noncomputable def vIter : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, x => Fv x (vIter n x)

private lemma norm_vIter_le (n : ℕ) {x : ℂ} (hx : ‖x‖ ≤ R0) : ‖vIter n x‖ ≤ Mv := by
  induction n with
  | zero => simp [vIter, Mv_pos.le]
  | succ n ih => exact norm_Fv_le hx ih

private lemma norm_vIter_succ_sub (n : ℕ) {x : ℂ} (hx : ‖x‖ ≤ R0) :
    ‖vIter (n + 1) x - vIter n x‖ ≤ Mv * (1 / 5 : ℝ) ^ n := by
  induction n with
  | zero =>
    simpa [vIter] using norm_Fv_le hx (by simp [Mv_pos.le] : ‖(0 : ℂ)‖ ≤ Mv)
  | succ n ih =>
    calc ‖vIter (n + 2) x - vIter (n + 1) x‖
        = ‖Fv x (vIter (n + 1) x) - Fv x (vIter n x)‖ := rfl
      _ ≤ (1 / 5 : ℝ) * ‖vIter (n + 1) x - vIter n x‖ :=
          norm_Fv_sub_le hx (norm_vIter_le (n + 1) hx) (norm_vIter_le n hx)
      _ ≤ (1 / 5 : ℝ) * (Mv * (1 / 5 : ℝ) ^ n) := by gcongr
      _ = Mv * (1 / 5 : ℝ) ^ (n + 1) := by ring

private lemma vIter_differentiableOn (n : ℕ) :
    DifferentiableOn ℂ (vIter n) (Metric.closedBall 0 R0) := by
  induction n with
  | zero =>
    exact differentiableOn_const 0
  | succ n ih =>
    intro x hx
    have hx' : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hvn := ih x hx
    have hden : DifferentiableWithinAt ℂ denV (Metric.closedBall 0 R0) x := by
      unfold denV; fun_prop
    have hnum : DifferentiableWithinAt ℂ
        (fun z => -(z ^ 2 + z ^ 4) + (z + 2 * z ^ 3 - z ^ 4) * (vIter n z) ^ 2 -
          z ^ 3 * (vIter n z) ^ 3) (Metric.closedBall 0 R0) x := by
      fun_prop (disch := assumption)
    exact hnum.div hden (denV_ne_zero hx')

private noncomputable def vFun (x : ℂ) : ℂ :=
  limUnder atTop (fun n => vIter n x)

private lemma vIter_cauchy {x : ℂ} (hx : ‖x‖ ≤ R0) : CauchySeq (fun n => vIter n x) := by
  refine cauchySeq_of_le_geometric (1 / 5 : ℝ) Mv (by norm_num) (fun n => ?_)
  rw [dist_eq_norm, norm_sub_rev]
  exact norm_vIter_succ_sub n hx

private lemma tendsto_vIter {x : ℂ} (hx : ‖x‖ ≤ R0) :
    Tendsto (fun n => vIter n x) atTop (𝓝 (vFun x)) :=
  (vIter_cauchy hx).tendsto_limUnder

private lemma norm_vIter_sub_vFun_le (n : ℕ) {x : ℂ} (hx : ‖x‖ ≤ R0) :
    ‖vIter n x - vFun x‖ ≤ (3 / 16 : ℝ) * (1 / 5 : ℝ) ^ n := by
  have hlim : Tendsto (fun m => ‖vIter n x - vIter m x‖) atTop (𝓝 ‖vIter n x - vFun x‖) :=
    (tendsto_const_nhds.sub (tendsto_vIter hx)).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have htel : ‖vIter n x - vIter (n + k) x‖ ≤
      ∑ i ∈ Finset.range k, ‖vIter (n + i + 1) x - vIter (n + i) x‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have htri : ‖vIter n x - vIter (n + (k + 1)) x‖ ≤
          ‖vIter n x - vIter (n + k) x‖ + ‖vIter (n + k) x - vIter (n + (k + 1)) x‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (vIter n x - vIter (n + k) x) (vIter (n + k) x - vIter (n + (k + 1)) x)
      rw [norm_sub_rev (vIter (n + k) x)] at htri
      have hidx : n + (k + 1) = n + k + 1 := by omega
      rw [hidx] at htri ⊢
      have ih' := ih (by omega)
      linarith
  have hsum : ∑ i ∈ Finset.range k, ‖vIter (n + i + 1) x - vIter (n + i) x‖ ≤
      ∑ i ∈ Finset.range k, Mv * (1 / 5 : ℝ) ^ (n + i) :=
    Finset.sum_le_sum fun i _ => norm_vIter_succ_sub (n + i) hx
  have hgeo : ∑ i ∈ Finset.range k, Mv * (1 / 5 : ℝ) ^ (n + i) ≤ (3 / 16 : ℝ) * (1 / 5 : ℝ) ^ n := by
    have hfactor : ∑ i ∈ Finset.range k, Mv * (1 / 5 : ℝ) ^ (n + i) =
        Mv * (1 / 5 : ℝ) ^ n * ∑ i ∈ Finset.range k, (1 / 5 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
    rw [hfactor, geom_sum_eq (by norm_num : (1 / 5 : ℝ) ≠ 1)]
    have hpos : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ k := by positivity
    have hpow : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ n := by positivity
    have hfrac : ((1 / 5 : ℝ) ^ k - 1) / (1 / 5 - 1) = (5 / 4 : ℝ) * (1 - (1 / 5 : ℝ) ^ k) := by
      ring
    rw [hfrac]
    have hMv_eq : Mv * (1 / 5 : ℝ) ^ n * ((5 / 4 : ℝ) * (1 - (1 / 5 : ℝ) ^ k)) =
        (3 / 16 : ℝ) * (1 / 5 : ℝ) ^ n * (1 - (1 / 5 : ℝ) ^ k) := by
      norm_num [Mv]; ring
    rw [hMv_eq]
    nlinarith
  linarith

private lemma tendstoUniformlyOn_vIter :
    TendstoUniformlyOn vIter vFun atTop (Metric.closedBall 0 R0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (3 / 16 : ℝ) * (1 / 5 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (by norm_num : (1 / 5 : ℝ) < 1)).const_mul (3 / 16 : ℝ)
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x hx
  have hx' : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [dist_comm, dist_eq_norm]
  exact (norm_vIter_sub_vFun_le n hx').trans_lt hn

private lemma vFun_continuousOn : ContinuousOn vFun (Metric.closedBall 0 R0) :=
  tendstoUniformlyOn_vIter.continuousOn
    (Eventually.of_forall fun n => (vIter_differentiableOn n).continuousOn).frequently

private lemma vFun_differentiableOn : DifferentiableOn ℂ vFun (Metric.ball 0 R0) := by
  refine (tendstoUniformlyOn_vIter.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (vIter_differentiableOn n).mono Metric.ball_subset_closedBall)
    Metric.isOpen_ball

private lemma norm_vFun_le {x : ℂ} (hx : ‖x‖ ≤ R0) : ‖vFun x‖ ≤ Mv :=
  le_of_tendsto (tendsto_vIter hx).norm (Eventually.of_forall fun n => norm_vIter_le n hx)

private lemma vFun_fixed {x : ℂ} (hx : ‖x‖ ≤ R0) : Fv x (vFun x) = vFun x := by
  have h1 : Tendsto (fun n => vIter (n + 1) x) atTop (𝓝 (vFun x)) :=
    (tendsto_vIter hx).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => Fv x (vIter n x)) atTop (𝓝 (Fv x (vFun x))) := by
    have hcont : ContinuousAt (Fv x) (vFun x) := by
      unfold Fv; fun_prop (disch := exact denV_ne_zero hx)
    exact hcont.tendsto.comp (tendsto_vIter hx)
  exact tendsto_nhds_unique h2 h1

private lemma vFun_eq {x : ℂ} (hx : ‖x‖ ≤ R0) :
    (x ^ 2 + x ^ 4) + denV x * vFun x + (-x - 2 * x ^ 3 + x ^ 4) * (vFun x) ^ 2 +
      x ^ 3 * (vFun x) ^ 3 = 0 := by
  have h := vFun_fixed hx
  unfold Fv at h
  rw [div_eq_iff (denV_ne_zero hx)] at h
  linear_combination -h

private lemma vFun_real {t : ℝ} (ht : |t| ≤ R0) : (vFun (t : ℂ)).im = 0 := by
  have hiter : ∀ n : ℕ, (vIter n (t : ℂ)).im = 0 := by
    intro n
    induction n with
    | zero => simp [vIter]
    | succ n ih =>
      have hre : vIter n (t : ℂ) = ((vIter n (t : ℂ)).re : ℂ) := by
        apply Complex.ext <;> simp [ih]
      change (Fv (t : ℂ) (vIter n (t : ℂ))).im = 0
      rw [hre]
      unfold Fv denV
      have heq : (-(↑t ^ 2 + ↑t ^ 4) + (↑t + 2 * ↑t ^ 3 - ↑t ^ 4) * ↑(vIter n ↑t).re ^ 2 -
            ↑t ^ 3 * ↑(vIter n ↑t).re ^ 3) / (1 + ↑t - ↑t ^ 2 + ↑t ^ 3 - 2 * ↑t ^ 4) =
          ((((-(t ^ 2 + t ^ 4) + (t + 2 * t ^ 3 - t ^ 4) * (vIter n ↑t).re ^ 2 -
            t ^ 3 * (vIter n ↑t).re ^ 3) / (1 + t - t ^ 2 + t ^ 3 - 2 * t ^ 4)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [heq, Complex.ofReal_im]
  have hlim : Tendsto (fun n => (vIter n (t : ℂ)).im) atTop (𝓝 (vFun (t : ℂ)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_vIter (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht))
  exact tendsto_nhds_unique hlim (by simp [hiter])

private lemma norm_vFun_real_le {t : ℝ} (ht1 : (0 : ℝ) ≤ t) (ht2 : t ≤ 2576 / 10000) :
    ‖vFun (t : ℂ)‖ ≤ 8 / 100 := by
  have htR : t ≤ R0 := ht2.trans (by norm_num [R0])
  have hht : ‖(t : ℂ)‖ ≤ 2576 / 10000 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht1]; exact ht2
  have hhtR : ‖(t : ℂ)‖ ≤ R0 := hht.trans (by norm_num [R0])
  have hfix := vFun_fixed hhtR
  have hv := norm_vFun_le hhtR
  have hden_real : (1 : ℝ) ≤ ‖denV (t : ℂ)‖ := by
    have hre : denV (t : ℂ) = ((1 + t - t ^ 2 + t ^ 3 - 2 * t ^ 4 : ℝ) : ℂ) := by
      unfold denV; push_cast; rfl
    rw [hre, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 1 ≤ 1 + t - t ^ 2 + t ^ 3 - 2 * t ^ 4 := by
      have : t ^ 2 ≤ R0 * t := by nlinarith
      have : t ^ 4 ≤ R0 ^ 3 * t := by
        have h1 : t ^ 2 ≤ R0 ^ 2 := by nlinarith
        have h2 : t ^ 3 ≤ R0 ^ 3 := by nlinarith
        nlinarith
      have : R0 + 2 * R0 ^ 3 ≤ 1 := by norm_num [R0]
      nlinarith
    rw [abs_of_nonneg (by linarith)]
    exact hpos
  rw [← hfix, Fv, norm_div]
  set rmax : ℝ := 2576 / 10000
  have hrmax : 0 ≤ rmax := by norm_num [rmax]
  have hnum : ‖-((t : ℂ) ^ 2 + (t : ℂ) ^ 4) + ((t : ℂ) + 2 * (t : ℂ) ^ 3 - (t : ℂ) ^ 4) * (vFun t) ^ 2 -
      (t : ℂ) ^ 3 * (vFun t) ^ 3‖ ≤
      (rmax ^ 2 + rmax ^ 4) + (rmax + 2 * rmax ^ 3 + rmax ^ 4) * Mv ^ 2 + rmax ^ 3 * Mv ^ 3 := by
    have ha : ‖-((t : ℂ) ^ 2 + (t : ℂ) ^ 4)‖ ≤ rmax ^ 2 + rmax ^ 4 := by
      rw [norm_neg]
      calc ‖(t : ℂ) ^ 2 + (t : ℂ) ^ 4‖ ≤ ‖(t : ℂ) ^ 2‖ + ‖(t : ℂ) ^ 4‖ := norm_add_le _ _
        _ = ‖(t : ℂ)‖ ^ 2 + ‖(t : ℂ)‖ ^ 4 := by simp [norm_pow]
        _ ≤ rmax ^ 2 + rmax ^ 4 := by gcongr
    have hb : ‖((t : ℂ) + 2 * (t : ℂ) ^ 3 - (t : ℂ) ^ 4) * (vFun t) ^ 2‖ ≤
        (rmax + 2 * rmax ^ 3 + rmax ^ 4) * Mv ^ 2 := by
      rw [norm_mul, norm_pow]
      have h1 : ‖(t : ℂ) + 2 * (t : ℂ) ^ 3 - (t : ℂ) ^ 4‖ ≤ rmax + 2 * rmax ^ 3 + rmax ^ 4 := by
        calc ‖(t : ℂ) + 2 * (t : ℂ) ^ 3 - (t : ℂ) ^ 4‖
            ≤ ‖(t : ℂ) + 2 * (t : ℂ) ^ 3‖ + ‖(t : ℂ) ^ 4‖ := norm_sub_le _ _
          _ ≤ ‖(t : ℂ)‖ + ‖2 * (t : ℂ) ^ 3‖ + ‖(t : ℂ) ^ 4‖ := by
            linarith [norm_add_le (t : ℂ) (2 * (t : ℂ) ^ 3)]
          _ = ‖(t : ℂ)‖ + 2 * ‖(t : ℂ)‖ ^ 3 + ‖(t : ℂ)‖ ^ 4 := by simp [norm_pow]
          _ ≤ rmax + 2 * rmax ^ 3 + rmax ^ 4 := by gcongr
      gcongr
    have hc : ‖(t : ℂ) ^ 3 * (vFun t) ^ 3‖ ≤ rmax ^ 3 * Mv ^ 3 := by
      rw [norm_mul, norm_pow, norm_pow]; gcongr
    calc _ ≤ ‖-((t : ℂ) ^ 2 + (t : ℂ) ^ 4) + ((t : ℂ) + 2 * (t : ℂ) ^ 3 - (t : ℂ) ^ 4) * (vFun t) ^ 2‖ +
            ‖(t : ℂ) ^ 3 * (vFun t) ^ 3‖ := norm_sub_le _ _
      _ ≤ ‖-((t : ℂ) ^ 2 + (t : ℂ) ^ 4)‖ +
            ‖((t : ℂ) + 2 * (t : ℂ) ^ 3 - (t : ℂ) ^ 4) * (vFun t) ^ 2‖ +
            ‖(t : ℂ) ^ 3 * (vFun t) ^ 3‖ := by
        linarith [norm_add_le (-((t : ℂ) ^ 2 + (t : ℂ) ^ 4))
          (((t : ℂ) + 2 * (t : ℂ) ^ 3 - (t : ℂ) ^ 4) * (vFun t) ^ 2)]
      _ ≤ _ := by linarith
  have hconst : (rmax ^ 2 + rmax ^ 4) + (rmax + 2 * rmax ^ 3 + rmax ^ 4) * Mv ^ 2 +
      rmax ^ 3 * Mv ^ 3 ≤ (8 / 100 : ℝ) := by norm_num [rmax, Mv]
  rw [div_le_iff₀ (by linarith)]
  exact (hnum.trans hconst).trans (by nlinarith)

/-! ## Section 2: Global cubic factorization, `Φ(x)`, and `Y₀(x)` on the slit disk -/

private noncomputable def uFun (x : ℂ) : ℂ := -1 + vFun x
private noncomputable def w3Fun (x : ℂ) : ℂ := x ^ 2 * uFun x
private noncomputable def p1Fun (x : ℂ) : ℂ := -1 + x ^ 3 + x ^ 2 * vFun x
private noncomputable def p0Fun (x : ℂ) : ℂ := x / (1 - vFun x)
private noncomputable def delta2Fun (x : ℂ) : ℂ := (p1Fun x) ^ 2 - 4 * p0Fun x

private def P0 (x y : ℂ) : ℂ :=
  -x ^ 3 * y ^ 3 + (-x + x ^ 2 + x ^ 3) * y ^ 2 + (1 - x ^ 2 - x ^ 3) * y - 1

private def P0y (x y : ℂ) : ℂ :=
  -3 * x ^ 3 * y ^ 2 + 2 * (-x + x ^ 2 + x ^ 3) * y + (1 - x ^ 2 - x ^ 3)

private def P0yy (x y : ℂ) : ℂ :=
  -6 * x ^ 3 * y + 2 * (-x + x ^ 2 + x ^ 3)

private def Q0 (x y : ℂ) : ℂ :=
  x ^ 3 * y ^ 3 - (x ^ 2 + x ^ 3) * y ^ 2 + (x ^ 2 + x ^ 3) * y

private lemma one_sub_vFun_ne_zero {x : ℂ} (hx : ‖x‖ ≤ R0) : 1 - vFun x ≠ 0 := by
  intro h0
  have hv := norm_vFun_le hx
  have : vFun x = 1 := by linear_combination -h0
  rw [this, norm_one] at hv
  norm_num [Mv] at hv

private lemma uFun_eq {x : ℂ} (hx : ‖x‖ ≤ R0) :
    x ^ 3 * (uFun x) ^ 3 - x * (1 - x ^ 2 - x ^ 3) * (uFun x) ^ 2 +
      (1 - x - x ^ 2) * uFun x + 1 = 0 := by
  have hv := vFun_eq hx
  unfold denV at hv
  unfold uFun
  linear_combination hv

private lemma P0_factor {x : ℂ} (hx : ‖x‖ ≤ R0) (y : ℂ) :
    P0 x y = -(1 - w3Fun x * y) * (1 + p1Fun x * y + p0Fun x * y ^ 2) := by
  have hu := uFun_eq hx
  have h1v : 1 - vFun x ≠ 0 := one_sub_vFun_ne_zero hx
  apply mul_right_cancel₀ h1v
  have h1 : P0 x y * (1 - vFun x) +
      (1 - w3Fun x * y) * (1 + p1Fun x * y + p0Fun x * y ^ 2) * (1 - vFun x) =
      x * y ^ 2 * (x ^ 3 * (uFun x) ^ 3 - x * (1 - x ^ 2 - x ^ 3) * (uFun x) ^ 2 +
        (1 - x - x ^ 2) * uFun x + 1) := by
    unfold P0 w3Fun p1Fun p0Fun uFun
    field_simp [h1v]
    ring
  rw [hu, mul_zero] at h1
  linear_combination h1

private lemma cubic_discrim_factor {x : ℂ} (hx : ‖x‖ ≤ R0) :
    -x ^ 2 * (1 + x ^ 2) * (3 * x ^ 8 + 8 * x ^ 7 + 5 * x ^ 6 + 2 * x ^ 5 +
      5 * x ^ 4 - 12 * x ^ 3 + 10 * x ^ 2 + 2 * x - 1) =
    (w3Fun x ^ 2 + p1Fun x * w3Fun x + p0Fun x) ^ 2 * delta2Fun x := by
  have hdisc := OMA.R_oeis_a243366_R1.discrim_identity x
  dsimp only at hdisc
  rw [← hdisc]
  have hu := uFun_eq hx
  have h1v : 1 - vFun x ≠ 0 := one_sub_vFun_ne_zero hx
  have hpow : (1 - vFun x) ^ 4 ≠ 0 := pow_ne_zero 4 h1v
  apply mul_right_cancel₀ hpow
  have hc1 : 1 - x ^ 2 * (1 + x) = w3Fun x - p1Fun x := by
    unfold w3Fun p1Fun uFun; ring
  have hc2 : -x + x ^ 2 * (1 + x) = w3Fun x * p1Fun x - p0Fun x := by
    have h1 : (-x + x ^ 2 * (1 + x) - (w3Fun x * p1Fun x - p0Fun x)) * (1 - vFun x) =
        x * (x ^ 3 * (uFun x) ^ 3 - x * (1 - x ^ 2 - x ^ 3) * (uFun x) ^ 2 +
          (1 - x - x ^ 2) * uFun x + 1) := by
      unfold w3Fun p1Fun p0Fun uFun; field_simp [h1v]; ring
    rw [hu, mul_zero] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h1v)
  have hc3 : -x ^ 3 = w3Fun x * p0Fun x := by
    unfold w3Fun p0Fun uFun; field_simp [h1v]; ring
  rw [hc1, hc2, hc3]
  unfold delta2Fun
  ring

private lemma delta2Fun_root {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    delta2Fun (r : ℂ) = 0 := by
  have hr0 : 0 < r := by linarith
  have hr : r ≤ R0 := hr_hi.trans (by norm_num [R0])
  have hrC : ‖(r : ℂ)‖ ≤ R0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr
  have hfac := cubic_discrim_factor hrC
  have hQC : 3 * (r : ℂ) ^ 8 + 8 * (r : ℂ) ^ 7 + 5 * (r : ℂ) ^ 6 + 2 * (r : ℂ) ^ 5 +
      5 * (r : ℂ) ^ 4 - 12 * (r : ℂ) ^ 3 + 10 * (r : ℂ) ^ 2 + 2 * (r : ℂ) - 1 = 0 := by
    exact_mod_cast hQ
  rw [hQC, mul_zero] at hfac
  have hne : w3Fun (r : ℂ) ^ 2 + p1Fun (r : ℂ) * w3Fun (r : ℂ) + p0Fun (r : ℂ) ≠ 0 := by
    intro h0
    have hv := norm_vFun_real_le hr0.le hr_hi
    have hu : ‖uFun (r : ℂ)‖ ≤ 1 + 8 / 100 := by
      calc ‖-1 + vFun (r : ℂ)‖ ≤ ‖(-1 : ℂ)‖ + ‖vFun (r : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 8 / 100 := by simp; linarith
    have hw3 : ‖w3Fun (r : ℂ)‖ ≤ R0 ^ 2 * (1 + 8 / 100) := by
      rw [w3Fun, norm_mul, norm_pow]; gcongr
    have hp1 : ‖p1Fun (r : ℂ)‖ ≤ 1 + R0 ^ 3 + R0 ^ 2 * (8 / 100) := by
      unfold p1Fun
      calc ‖-1 + (r : ℂ) ^ 3 + (r : ℂ) ^ 2 * vFun (r : ℂ)‖
          ≤ ‖-1 + (r : ℂ) ^ 3‖ + ‖(r : ℂ) ^ 2 * vFun (r : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(-1 : ℂ)‖ + ‖(r : ℂ) ^ 3‖ + ‖(r : ℂ) ^ 2 * vFun (r : ℂ)‖ := by
          linarith [norm_add_le (-1 : ℂ) ((r : ℂ) ^ 3)]
        _ = 1 + ‖(r : ℂ)‖ ^ 3 + ‖(r : ℂ)‖ ^ 2 * ‖vFun (r : ℂ)‖ := by simp [norm_pow]
        _ ≤ 1 + R0 ^ 3 + R0 ^ 2 * (8 / 100) := by gcongr
    have hden : ‖1 - vFun (r : ℂ)‖ ≤ 1 + 8 / 100 := by
      calc ‖1 - vFun (r : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖vFun (r : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 8 / 100 := by simp; linarith
    have hp0_ge : (2575 / 10000 : ℝ) / (1 + 8 / 100) ≤ ‖p0Fun (r : ℂ)‖ := by
      rw [p0Fun, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hpos : 0 < ‖1 - vFun (r : ℂ)‖ := norm_pos_iff.mpr (one_sub_vFun_ne_zero hrC)
      exact (div_le_div_of_nonneg_right hr_lo (by norm_num)).trans
        (div_le_div_of_nonneg_left hr0.le hpos hden)
    have htri : ‖p0Fun (r : ℂ)‖ ≤ ‖w3Fun (r : ℂ)‖ ^ 2 + ‖p1Fun (r : ℂ)‖ * ‖w3Fun (r : ℂ)‖ := by
      have : p0Fun (r : ℂ) = -(w3Fun (r : ℂ) ^ 2 + p1Fun (r : ℂ) * w3Fun (r : ℂ)) := by
        linear_combination h0
      rw [this, norm_neg]
      calc ‖w3Fun (r : ℂ) ^ 2 + p1Fun (r : ℂ) * w3Fun (r : ℂ)‖
          ≤ ‖w3Fun (r : ℂ) ^ 2‖ + ‖p1Fun (r : ℂ) * w3Fun (r : ℂ)‖ := norm_add_le _ _
        _ = ‖w3Fun (r : ℂ)‖ ^ 2 + ‖p1Fun (r : ℂ)‖ * ‖w3Fun (r : ℂ)‖ := by simp [norm_pow]
    have hbig : (R0 ^ 2 * (1 + 8 / 100)) ^ 2 + (1 + R0 ^ 3 + R0 ^ 2 * (8 / 100)) *
        (R0 ^ 2 * (1 + 8 / 100)) < (2575 / 10000 : ℝ) / (1 + 8 / 100) := by norm_num [R0]
    have hw3_sq : ‖w3Fun (r : ℂ)‖ ^ 2 ≤ (R0 ^ 2 * (1 + 8 / 100)) ^ 2 := by gcongr
    have hpw : ‖p1Fun (r : ℂ)‖ * ‖w3Fun (r : ℂ)‖ ≤
        (1 + R0 ^ 3 + R0 ^ 2 * (8 / 100)) * (R0 ^ 2 * (1 + 8 / 100)) := by gcongr
    linarith
  rcases mul_eq_zero.mp hfac.symm with h1 | h2
  · exact (hne (eq_zero_of_pow_eq_zero h1)).elim
  · exact h2

private lemma vFun_zero : vFun 0 = 0 := by
  have hiter : ∀ n : ℕ, vIter n 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change Fv 0 (vIter n 0) = 0
      rw [ih]; unfold Fv denV; simp
  have hlim := tendsto_vIter (by simp [R0_pos.le] : ‖(0 : ℂ)‖ ≤ R0)
  exact tendsto_nhds_unique hlim (by simp [hiter])

private lemma norm_pow_sub_pow_le {x y : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (k : ℕ) :
    ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * R ^ k * ‖x - y‖ := by
  simpa using OMA.R_oeis_a243366_R1.disk_power hx hy k

private lemma norm_vFun_sub_le {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2576 / 10000) {x : ℂ} (hx : ‖x‖ ≤ R0) :
    ‖vFun x - vFun (r : ℂ)‖ ≤ (145 / 100 : ℝ) * ‖x - (r : ℂ)‖ := by
  have hrR : r ≤ R0 := hr.trans (by norm_num [R0])
  have hrC : ‖(r : ℂ)‖ ≤ R0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hrR
  have hvx : ‖vFun x‖ ≤ Mv := norm_vFun_le hx
  have hvr : ‖vFun (r : ℂ)‖ ≤ 8 / 100 := norm_vFun_real_le hr0.le hr
  have hvrM : ‖vFun (r : ℂ)‖ ≤ Mv := hvr.trans (by norm_num [Mv])
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hvx0 : 0 ≤ ‖vFun x‖ := norm_nonneg _
  have hvr0 : 0 ≤ ‖vFun (r : ℂ)‖ := norm_nonneg _
  have hxr0 : 0 ≤ ‖x - (r : ℂ)‖ := norm_nonneg _
  have eqx := vFun_eq hx
  have eqr := vFun_eq hrC
  set vx := vFun x
  set vr := vFun (r : ℂ)
  set rc : ℂ := (r : ℂ)
  have hsub :
      (denV x - ((x + 2 * x ^ 3 - x ^ 4) * (vx + vr) - x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2))) *
        (vx - vr) =
      -((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4))
      - ((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr
      + ((x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)) * vr ^ 2
      - (x ^ 3 - rc ^ 3) * vr ^ 3 := by
    unfold denV at eqx eqr ⊢
    linear_combination eqx - eqr
  have hp1 : ‖x - rc‖ = 1 * ‖x - rc‖ := by ring
  have hp2 : ‖x ^ 2 - rc ^ 2‖ ≤ 2 * R0 * ‖x - rc‖ := by
    simpa using norm_pow_sub_pow_le hx hrC 1
  have hp3 : ‖x ^ 3 - rc ^ 3‖ ≤ 3 * R0 ^ 2 * ‖x - rc‖ := by
    simpa using norm_pow_sub_pow_le hx hrC 2
  have hp4 : ‖x ^ 4 - rc ^ 4‖ ≤ 4 * R0 ^ 3 * ‖x - rc‖ := by
    simpa using norm_pow_sub_pow_le hx hrC 3
  have hlhs_fac : (53 / 100 : ℝ) ≤
      ‖denV x - ((x + 2 * x ^ 3 - x ^ 4) * (vx + vr) - x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2))‖ := by
    have hden := norm_denV_ge hx
    have hlip : ‖(x + 2 * x ^ 3 - x ^ 4) * (vx + vr) - x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2)‖ ≤
        (R0 + 2 * R0 ^ 3 + R0 ^ 4) * (2 * Mv) + R0 ^ 3 * (3 * Mv ^ 2) := by
      have ha : ‖x + 2 * x ^ 3 - x ^ 4‖ ≤ R0 + 2 * R0 ^ 3 + R0 ^ 4 := by
        calc ‖x + 2 * x ^ 3 - x ^ 4‖
            ≤ ‖x + 2 * x ^ 3‖ + ‖x ^ 4‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + ‖2 * x ^ 3‖ + ‖x ^ 4‖ := by linarith [norm_add_le x (2 * x ^ 3)]
          _ = ‖x‖ + 2 * ‖x‖ ^ 3 + ‖x‖ ^ 4 := by simp [norm_pow]
          _ ≤ R0 + 2 * R0 ^ 3 + R0 ^ 4 := by gcongr
      have hb : ‖vx + vr‖ ≤ 2 * Mv := by
        calc ‖vx + vr‖ ≤ ‖vx‖ + ‖vr‖ := norm_add_le _ _
          _ ≤ 2 * Mv := by linarith
      have hc : ‖vx ^ 2 + vx * vr + vr ^ 2‖ ≤ 3 * Mv ^ 2 := by
        calc ‖vx ^ 2 + vx * vr + vr ^ 2‖
            ≤ ‖vx ^ 2 + vx * vr‖ + ‖vr ^ 2‖ := norm_add_le _ _
          _ ≤ ‖vx ^ 2‖ + ‖vx * vr‖ + ‖vr ^ 2‖ := by linarith [norm_add_le (vx ^ 2) (vx * vr)]
          _ = ‖vx‖ ^ 2 + ‖vx‖ * ‖vr‖ + ‖vr‖ ^ 2 := by simp [norm_pow]
          _ ≤ Mv ^ 2 + Mv * Mv + Mv ^ 2 := by gcongr
          _ = 3 * Mv ^ 2 := by ring
      calc ‖(x + 2 * x ^ 3 - x ^ 4) * (vx + vr) - x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2)‖
          ≤ ‖(x + 2 * x ^ 3 - x ^ 4) * (vx + vr)‖ + ‖x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2)‖ :=
            norm_sub_le _ _
        _ = ‖x + 2 * x ^ 3 - x ^ 4‖ * ‖vx + vr‖ + ‖x‖ ^ 3 * ‖vx ^ 2 + vx * vr + vr ^ 2‖ := by
            simp [norm_pow]
        _ ≤ (R0 + 2 * R0 ^ 3 + R0 ^ 4) * (2 * Mv) + R0 ^ 3 * (3 * Mv ^ 2) := by gcongr
    have hnum_c : (R0 + 2 * R0 ^ 3 + R0 ^ 4) * (2 * Mv) + R0 ^ 3 * (3 * Mv ^ 2) ≤ 10 / 100 := by
      norm_num [R0, Mv]
    have hrev := norm_sub_norm_le (denV x)
      ((x + 2 * x ^ 3 - x ^ 4) * (vx + vr) - x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2))
    have hlip' := hlip.trans hnum_c
    linarith
  have hrhs :
      ‖-((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4))
        - ((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr
        + ((x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)) * vr ^ 2
        - (x ^ 3 - rc ^ 3) * vr ^ 3‖ ≤
      ((2 * R0 + 4 * R0 ^ 3) +
       (1 + 2 * R0 + 3 * R0 ^ 2 + 8 * R0 ^ 3) * (8 / 100 : ℝ) +
       (1 + 6 * R0 ^ 2 + 4 * R0 ^ 3) * (8 / 100 : ℝ) ^ 2 +
       (3 * R0 ^ 2) * (8 / 100 : ℝ) ^ 3) * ‖x - rc‖ := by
    have ht1 : ‖-((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4))‖ ≤ (2 * R0 + 4 * R0 ^ 3) * ‖x - rc‖ := by
      rw [norm_neg]
      calc ‖(x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4)‖
          ≤ ‖x ^ 2 - rc ^ 2‖ + ‖x ^ 4 - rc ^ 4‖ := norm_add_le _ _
        _ ≤ 2 * R0 * ‖x - rc‖ + 4 * R0 ^ 3 * ‖x - rc‖ := by linarith
        _ = (2 * R0 + 4 * R0 ^ 3) * ‖x - rc‖ := by ring
    have ht2 : ‖((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr‖ ≤
        (1 + 2 * R0 + 3 * R0 ^ 2 + 8 * R0 ^ 3) * (8 / 100 : ℝ) * ‖x - rc‖ := by
      rw [norm_mul]
      have ha : ‖(x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)‖ ≤
          (1 + 2 * R0 + 3 * R0 ^ 2 + 8 * R0 ^ 3) * ‖x - rc‖ := by
        calc _ ≤ ‖(x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3)‖ + ‖2 * (x ^ 4 - rc ^ 4)‖ :=
              norm_sub_le _ _
          _ ≤ ‖(x - rc) - (x ^ 2 - rc ^ 2)‖ + ‖x ^ 3 - rc ^ 3‖ + ‖2 * (x ^ 4 - rc ^ 4)‖ := by
              linarith [norm_add_le ((x - rc) - (x ^ 2 - rc ^ 2)) (x ^ 3 - rc ^ 3)]
          _ ≤ ‖x - rc‖ + ‖x ^ 2 - rc ^ 2‖ + ‖x ^ 3 - rc ^ 3‖ + 2 * ‖x ^ 4 - rc ^ 4‖ := by
              have h2 : ‖(2 : ℂ) * (x ^ 4 - rc ^ 4)‖ = 2 * ‖x ^ 4 - rc ^ 4‖ := by simp
              linarith [norm_sub_le (x - rc) (x ^ 2 - rc ^ 2)]
          _ ≤ _ := by linarith
      calc _ ≤ ((1 + 2 * R0 + 3 * R0 ^ 2 + 8 * R0 ^ 3) * ‖x - rc‖) * (8 / 100 : ℝ) := by gcongr
        _ = _ := by ring
    have ht3 : ‖((x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)) * vr ^ 2‖ ≤
        (1 + 6 * R0 ^ 2 + 4 * R0 ^ 3) * (8 / 100 : ℝ) ^ 2 * ‖x - rc‖ := by
      rw [norm_mul, norm_pow]
      have ha : ‖(x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)‖ ≤
          (1 + 6 * R0 ^ 2 + 4 * R0 ^ 3) * ‖x - rc‖ := by
        calc _ ≤ ‖(x - rc) + 2 * (x ^ 3 - rc ^ 3)‖ + ‖x ^ 4 - rc ^ 4‖ := norm_sub_le _ _
          _ ≤ ‖x - rc‖ + ‖2 * (x ^ 3 - rc ^ 3)‖ + ‖x ^ 4 - rc ^ 4‖ := by
              linarith [norm_add_le (x - rc) (2 * (x ^ 3 - rc ^ 3))]
          _ = ‖x - rc‖ + 2 * ‖x ^ 3 - rc ^ 3‖ + ‖x ^ 4 - rc ^ 4‖ := by simp
          _ ≤ _ := by linarith
      calc _ ≤ ((1 + 6 * R0 ^ 2 + 4 * R0 ^ 3) * ‖x - rc‖) * (8 / 100 : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    have ht4 : ‖(x ^ 3 - rc ^ 3) * vr ^ 3‖ ≤ (3 * R0 ^ 2) * (8 / 100 : ℝ) ^ 3 * ‖x - rc‖ := by
      rw [norm_mul, norm_pow]
      calc _ ≤ (3 * R0 ^ 2 * ‖x - rc‖) * (8 / 100 : ℝ) ^ 3 := by gcongr
        _ = _ := by ring
    calc _ ≤ ‖-((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4))
              - ((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr
              + ((x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)) * vr ^ 2‖ +
            ‖(x ^ 3 - rc ^ 3) * vr ^ 3‖ := norm_sub_le _ _
      _ ≤ ‖-((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4))
              - ((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr‖ +
            ‖((x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)) * vr ^ 2‖ +
            ‖(x ^ 3 - rc ^ 3) * vr ^ 3‖ := by
          linarith [norm_add_le
            (-((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4)) -
              ((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr)
            (((x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)) * vr ^ 2)]
      _ ≤ ‖-((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4))‖ +
            ‖((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr‖ +
            ‖((x - rc) + 2 * (x ^ 3 - rc ^ 3) - (x ^ 4 - rc ^ 4)) * vr ^ 2‖ +
            ‖(x ^ 3 - rc ^ 3) * vr ^ 3‖ := by
          linarith [norm_sub_le (-((x ^ 2 - rc ^ 2) + (x ^ 4 - rc ^ 4)))
            (((x - rc) - (x ^ 2 - rc ^ 2) + (x ^ 3 - rc ^ 3) - 2 * (x ^ 4 - rc ^ 4)) * vr)]
      _ ≤ (2 * R0 + 4 * R0 ^ 3) * ‖x - rc‖ +
            (1 + 2 * R0 + 3 * R0 ^ 2 + 8 * R0 ^ 3) * (8 / 100 : ℝ) * ‖x - rc‖ +
            (1 + 6 * R0 ^ 2 + 4 * R0 ^ 3) * (8 / 100 : ℝ) ^ 2 * ‖x - rc‖ +
            (3 * R0 ^ 2) * (8 / 100 : ℝ) ^ 3 * ‖x - rc‖ :=
          add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
      _ = _ := by ring
  have hconst : (2 * R0 + 4 * R0 ^ 3) +
      (1 + 2 * R0 + 3 * R0 ^ 2 + 8 * R0 ^ 3) * (8 / 100 : ℝ) +
      (1 + 6 * R0 ^ 2 + 4 * R0 ^ 3) * (8 / 100 : ℝ) ^ 2 +
      (3 * R0 ^ 2) * (8 / 100 : ℝ) ^ 3 ≤ (53 / 100 : ℝ) * (145 / 100 : ℝ) := by
    norm_num [R0]
  have hnorm_eq : ‖denV x - ((x + 2 * x ^ 3 - x ^ 4) * (vx + vr) -
      x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2))‖ * ‖vx - vr‖ ≤
      ((53 / 100 : ℝ) * (145 / 100 : ℝ)) * ‖x - rc‖ := by
    rw [← norm_mul, hsub]
    exact hrhs.trans (mul_le_mul_of_nonneg_right hconst hxr0)
  have hmul : (53 / 100 : ℝ) * ‖vx - vr‖ ≤
      ‖denV x - ((x + 2 * x ^ 3 - x ^ 4) * (vx + vr) -
        x ^ 3 * (vx ^ 2 + vx * vr + vr ^ 2))‖ * ‖vx - vr‖ :=
    mul_le_mul_of_nonneg_right hlhs_fac (norm_nonneg _)
  nlinarith

private lemma delta2Fun_differentiableOn :
    DifferentiableOn ℂ delta2Fun (Metric.ball 0 R0) := by
  intro x hx
  have hx' : ‖x‖ ≤ R0 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hv := vFun_differentiableOn x hx
  have hp1 : DifferentiableWithinAt ℂ p1Fun (Metric.ball 0 R0) x := by
    unfold p1Fun; fun_prop (disch := assumption)
  have hp0 : DifferentiableWithinAt ℂ p0Fun (Metric.ball 0 R0) x := by
    unfold p0Fun
    have h1v : DifferentiableWithinAt ℂ (fun z => 1 - vFun z) (Metric.ball 0 R0) x := by
      fun_prop (disch := assumption)
    exact differentiableWithinAt_id.div h1v (one_sub_vFun_ne_zero hx')
  unfold delta2Fun
  exact (hp1.pow 2).sub (hp0.const_mul 4)

/-- `Phi r x = Δ₂(x) / (1 - x/r)` with its removable singularity at `x = r` filled in. -/
private noncomputable def Phi (r : ℝ) : ℂ → ℂ :=
  Function.update (fun z => delta2Fun z / (1 - z / (r : ℂ))) (r : ℂ)
    (-(r : ℂ) * deriv delta2Fun (r : ℂ))

private lemma Phi_eq_div {r : ℝ} {x : ℂ} (hxr : x ≠ (r : ℂ)) :
    Phi r x = delta2Fun x / (1 - x / (r : ℂ)) :=
  Function.update_of_ne hxr _ _

private lemma norm_Phi_sub_four_r_le_of_ne {r : ℝ} (hr_lo : 2575 / 10000 ≤ r)
    (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : ‖x‖ ≤ R0) (hxr : x ≠ (r : ℂ)) :
    ‖Phi r x - 4 * (r : ℂ)‖ ≤ 87 / 100 := by
  have hr0 : 0 < r := by linarith
  have hrR : r ≤ R0 := by norm_num [R0] at *; linarith
  have hrC : ‖(r : ℂ)‖ ≤ R0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hrR
  have hdel_r : delta2Fun (r : ℂ) = 0 := delta2Fun_root hr_lo hr_hi hQ
  have h1vx : 1 - vFun x ≠ 0 := one_sub_vFun_ne_zero hx
  have h1vr : 1 - vFun (r : ℂ) ≠ 0 := one_sub_vFun_ne_zero hrC
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hsub_ne : x - (r : ℂ) ≠ 0 := sub_ne_zero.mpr hxr
  set rc : ℂ := (r : ℂ)
  set vx := vFun x
  set vr := vFun rc
  -- Exact algebraic decomposition of `Phi r x - 4 * r`
  have hdecomp : Phi r x - 4 * rc =
      -rc * (p1Fun x + p1Fun rc) * ((p1Fun x - p1Fun rc) / (x - rc))
      + 4 * rc * vx / (1 - vx)
      + 4 * rc ^ 2 * ((vx - vr) / (x - rc)) / ((1 - vx) * (1 - vr)) := by
    rw [Phi_eq_div hxr]
    have hdel_sub : delta2Fun x = delta2Fun x - delta2Fun rc := by rw [hdel_r, sub_zero]
    rw [hdel_sub]
    unfold delta2Fun p0Fun
    have h1 : 1 - x / rc = -(x - rc) / rc := by field_simp [hrc0]; ring
    rw [h1]
    change ((p1Fun x ^ 2 - 4 * (x / (1 - vx))) - (p1Fun rc ^ 2 - 4 * (rc / (1 - vr)))) /
        (-(x - rc) / rc) - 4 * rc = _
    field_simp [hrc0, hsub_ne, h1vx, h1vr]
    ring
  have hvx : ‖vx‖ ≤ Mv := norm_vFun_le hx
  have hvr : ‖vr‖ ≤ 8 / 100 := norm_vFun_real_le hr0.le hr_hi
  have hdv : ‖(vx - vr) / (x - rc)‖ ≤ 145 / 100 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hsub_ne)]
    exact norm_vFun_sub_le hr0 hr_hi hx
  have h1vx_ge : 1 - Mv ≤ ‖1 - vx‖ := by
    have := norm_sub_norm_le (1 : ℂ) vx
    simp at this; linarith
  have h1vr_ge : 1 - 8 / 100 ≤ ‖1 - vr‖ := by
    have := norm_sub_norm_le (1 : ℂ) vr
    simp at this; linarith
  have hp1_sum : ‖p1Fun x + p1Fun rc‖ ≤ 2 + 2 * R0 ^ 3 + R0 ^ 2 * (Mv + 8 / 100) := by
    unfold p1Fun
    have heq : (-1 + x ^ 3 + x ^ 2 * vx) + (-1 + rc ^ 3 + rc ^ 2 * vr) =
        (-2 : ℂ) + x ^ 3 + rc ^ 3 + x ^ 2 * vx + rc ^ 2 * vr := by ring
    rw [heq]
    have h1 : ‖(-2 : ℂ) + x ^ 3 + rc ^ 3 + x ^ 2 * vx + rc ^ 2 * vr‖ ≤
        ‖(-2 : ℂ)‖ + ‖x ^ 3‖ + ‖rc ^ 3‖ + ‖x ^ 2 * vx‖ + ‖rc ^ 2 * vr‖ := by
      calc _ ≤ ‖(-2 : ℂ) + x ^ 3 + rc ^ 3 + x ^ 2 * vx‖ + ‖rc ^ 2 * vr‖ := norm_add_le _ _
        _ ≤ ‖(-2 : ℂ) + x ^ 3 + rc ^ 3‖ + ‖x ^ 2 * vx‖ + ‖rc ^ 2 * vr‖ := by
            linarith [norm_add_le ((-2 : ℂ) + x ^ 3 + rc ^ 3) (x ^ 2 * vx)]
        _ ≤ ‖(-2 : ℂ) + x ^ 3‖ + ‖rc ^ 3‖ + ‖x ^ 2 * vx‖ + ‖rc ^ 2 * vr‖ := by
            linarith [norm_add_le ((-2 : ℂ) + x ^ 3) (rc ^ 3)]
        _ ≤ ‖(-2 : ℂ)‖ + ‖x ^ 3‖ + ‖rc ^ 3‖ + ‖x ^ 2 * vx‖ + ‖rc ^ 2 * vr‖ := by
            linarith [norm_add_le (-2 : ℂ) (x ^ 3)]
    have h2 : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [h2, norm_pow, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow] at h1
    have h3 : ‖x‖ ^ 3 ≤ R0 ^ 3 := by gcongr
    have h4 : ‖rc‖ ^ 3 ≤ R0 ^ 3 := by gcongr
    have h5 : ‖x‖ ^ 2 * ‖vx‖ ≤ R0 ^ 2 * Mv := by gcongr
    have h6 : ‖rc‖ ^ 2 * ‖vr‖ ≤ R0 ^ 2 * (8 / 100) := by gcongr
    calc ‖(-2 : ℂ) + x ^ 3 + rc ^ 3 + x ^ 2 * vx + rc ^ 2 * vr‖
        ≤ 2 + ‖x‖ ^ 3 + ‖rc‖ ^ 3 + ‖x‖ ^ 2 * ‖vx‖ + ‖rc‖ ^ 2 * ‖vr‖ := h1
      _ ≤ 2 + R0 ^ 3 + R0 ^ 3 + R0 ^ 2 * Mv + R0 ^ 2 * (8 / 100) :=
          add_le_add (add_le_add (add_le_add (add_le_add le_rfl h3) h4) h5) h6
      _ = 2 + 2 * R0 ^ 3 + R0 ^ 2 * (Mv + 8 / 100) := by ring
  have hdp1 : ‖(p1Fun x - p1Fun rc) / (x - rc)‖ ≤
      3 * R0 ^ 2 + 2 * R0 * (8 / 100) + R0 ^ 2 * (145 / 100) := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hsub_ne)]
    have heq : p1Fun x - p1Fun rc =
        (x ^ 3 - rc ^ 3) + (x ^ 2 - rc ^ 2) * vr + x ^ 2 * (vx - vr) := by
      unfold p1Fun; ring
    rw [heq]
    have hp3 : ‖x ^ 3 - rc ^ 3‖ ≤ 3 * R0 ^ 2 * ‖x - rc‖ := by
      simpa using norm_pow_sub_pow_le hx hrC 2
    have hp2 : ‖x ^ 2 - rc ^ 2‖ ≤ 2 * R0 * ‖x - rc‖ := by
      simpa using norm_pow_sub_pow_le hx hrC 1
    have hvxr := norm_vFun_sub_le hr0 hr_hi hx
    calc ‖(x ^ 3 - rc ^ 3) + (x ^ 2 - rc ^ 2) * vr + x ^ 2 * (vx - vr)‖
        ≤ ‖(x ^ 3 - rc ^ 3) + (x ^ 2 - rc ^ 2) * vr‖ + ‖x ^ 2 * (vx - vr)‖ := norm_add_le _ _
      _ ≤ ‖x ^ 3 - rc ^ 3‖ + ‖(x ^ 2 - rc ^ 2) * vr‖ + ‖x ^ 2 * (vx - vr)‖ := by
          linarith [norm_add_le (x ^ 3 - rc ^ 3) ((x ^ 2 - rc ^ 2) * vr)]
      _ = ‖x ^ 3 - rc ^ 3‖ + ‖x ^ 2 - rc ^ 2‖ * ‖vr‖ + ‖x‖ ^ 2 * ‖vx - vr‖ := by
          simp [norm_pow]
      _ ≤ 3 * R0 ^ 2 * ‖x - rc‖ + (2 * R0 * ‖x - rc‖) * (8 / 100) +
            R0 ^ 2 * ((145 / 100) * ‖x - rc‖) := by gcongr
      _ = _ := by ring
  have hrc_norm : ‖rc‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have ht1 : ‖-rc * (p1Fun x + p1Fun rc) * ((p1Fun x - p1Fun rc) / (x - rc))‖ ≤
      (2576 / 10000 : ℝ) * (2 + 2 * R0 ^ 3 + R0 ^ 2 * (Mv + 8 / 100)) *
      (3 * R0 ^ 2 + 2 * R0 * (8 / 100) + R0 ^ 2 * (145 / 100)) := by
    rw [norm_mul, norm_mul, norm_neg, hrc_norm]
    gcongr
  have ht2 : ‖4 * rc * vx / (1 - vx)‖ ≤ 4 * (2576 / 10000 : ℝ) * Mv / (1 - Mv) := by
    rw [norm_div, norm_mul, norm_mul, hrc_norm]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have hpos : 0 < 1 - Mv := by norm_num [Mv]
    exact div_le_div₀ (by positivity) (by gcongr) hpos h1vx_ge
  have ht3 : ‖4 * rc ^ 2 * ((vx - vr) / (x - rc)) / ((1 - vx) * (1 - vr))‖ ≤
      4 * (2576 / 10000 : ℝ) ^ 2 * (145 / 100) / ((1 - Mv) * (1 - 8 / 100)) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_mul, hrc_norm]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have hden_ge : (1 - Mv) * (1 - 8 / 100) ≤ ‖1 - vx‖ * ‖1 - vr‖ := by
      have : 0 ≤ 1 - Mv := by norm_num [Mv]
      have : 0 ≤ 1 - 8 / 100 := by norm_num
      gcongr
    have hpos : 0 < (1 - Mv) * (1 - 8 / 100) := by norm_num [Mv]
    exact div_le_div₀ (by positivity) (by gcongr) hpos hden_ge
  rw [hdecomp]
  have hsum :
      (2576 / 10000 : ℝ) * (2 + 2 * R0 ^ 3 + R0 ^ 2 * (Mv + 8 / 100)) *
        (3 * R0 ^ 2 + 2 * R0 * (8 / 100) + R0 ^ 2 * (145 / 100)) +
      4 * (2576 / 10000 : ℝ) * Mv / (1 - Mv) +
      4 * (2576 / 10000 : ℝ) ^ 2 * (145 / 100) / ((1 - Mv) * (1 - 8 / 100)) ≤ 87 / 100 := by
    norm_num [R0, Mv]
  calc ‖-rc * (p1Fun x + p1Fun rc) * ((p1Fun x - p1Fun rc) / (x - rc)) +
          4 * rc * vx / (1 - vx) +
          4 * rc ^ 2 * ((vx - vr) / (x - rc)) / ((1 - vx) * (1 - vr))‖
      ≤ ‖-rc * (p1Fun x + p1Fun rc) * ((p1Fun x - p1Fun rc) / (x - rc)) +
          4 * rc * vx / (1 - vx)‖ +
        ‖4 * rc ^ 2 * ((vx - vr) / (x - rc)) / ((1 - vx) * (1 - vr))‖ := norm_add_le _ _
    _ ≤ ‖-rc * (p1Fun x + p1Fun rc) * ((p1Fun x - p1Fun rc) / (x - rc))‖ +
        ‖4 * rc * vx / (1 - vx)‖ +
        ‖4 * rc ^ 2 * ((vx - vr) / (x - rc)) / ((1 - vx) * (1 - vr))‖ := by
        linarith [norm_add_le
          (-rc * (p1Fun x + p1Fun rc) * ((p1Fun x - p1Fun rc) / (x - rc)))
          (4 * rc * vx / (1 - vx))]
    _ ≤ _ := by linarith

private lemma Phi_tendsto_at_r {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    Tendsto (fun z => delta2Fun z / (1 - z / (r : ℂ))) (𝓝[≠] (r : ℂ))
      (𝓝 (-(r : ℂ) * deriv delta2Fun (r : ℂ))) := by
  have hr0 : 0 < r := by linarith
  have hrR : r < R0 := by norm_num [R0]; linarith
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R0 := by
    simp [Metric.mem_ball, dist_zero_right, Complex.norm_real, abs_of_pos hr0, hrR]
  have hdiff : DifferentiableAt ℂ delta2Fun (r : ℂ) :=
    delta2Fun_differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds hr_mem)
  have hdel_r : delta2Fun (r : ℂ) = 0 := delta2Fun_root hr_lo hr_hi hQ
  have hderiv : Tendsto (fun z => (delta2Fun z - delta2Fun (r : ℂ)) / (z - (r : ℂ)))
      (𝓝[≠] (r : ℂ)) (𝓝 (deriv delta2Fun (r : ℂ))) := by
    have hs := hdiff.hasDerivAt.tendsto_slope
    refine hs.congr fun z => ?_
    simp [slope_def_field]
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hlim := hderiv.const_mul (-(r : ℂ))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzr : z ≠ (r : ℂ) := hz
  have hsub : z - (r : ℂ) ≠ 0 := sub_ne_zero.mpr hzr
  have h1m : 1 - z / (r : ℂ) ≠ 0 := by
    intro h0
    have := sub_eq_zero.mp h0
    rw [eq_div_iff hrc0] at this
    exact hzr (by simpa using this.symm)
  rw [hdel_r, sub_zero]
  field_simp [hrc0, hsub, h1m]
  ring

private lemma Phi_differentiableOn {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    DifferentiableOn ℂ (Phi r) (Metric.ball 0 R0) := by
  have hr0 : 0 < r := by linarith
  have hrR : r < R0 := by norm_num [R0]; linarith
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R0 := by
    simp [Metric.mem_ball, dist_zero_right, Complex.norm_real, abs_of_pos hr0, hrR]
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hdiff_punct : DifferentiableOn ℂ (fun z => delta2Fun z / (1 - z / (r : ℂ)))
      (Metric.ball 0 R0 \ {(r : ℂ)}) := by
    intro z hz
    have hzr : z ≠ (r : ℂ) := by simpa using hz.2
    have h1m : 1 - z / (r : ℂ) ≠ 0 := by
      intro h0
      have := sub_eq_zero.mp h0
      rw [eq_div_iff hrc0] at this
      exact hzr (by simpa using this.symm)
    have hnum : DifferentiableWithinAt ℂ delta2Fun (Metric.ball 0 R0 \ {(r : ℂ)}) z :=
      (delta2Fun_differentiableOn z hz.1).mono Set.sdiff_subset
    have hden : DifferentiableWithinAt ℂ (fun w => 1 - w / (r : ℂ))
        (Metric.ball 0 R0 \ {(r : ℂ)}) z := by fun_prop
    exact hnum.div hden h1m
  have hlim := Phi_tendsto_at_r hr_lo hr_hi hQ
  have hlim_eq : limUnder (𝓝[≠] (r : ℂ)) (fun z => delta2Fun z / (1 - z / (r : ℂ))) =
      -(r : ℂ) * deriv delta2Fun (r : ℂ) := hlim.limUnder_eq
  have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO
    (Metric.isOpen_ball.mem_nhds hr_mem)
    hdiff_punct
    (by
      have hsub_t : Tendsto (fun z : ℂ => z - (r : ℂ)) (𝓝[≠] (r : ℂ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun z : ℂ => z - (r : ℂ)) (r : ℂ) := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun z => (z - (r : ℂ)) * (delta2Fun z / (1 - z / (r : ℂ))))
          (𝓝[≠] (r : ℂ)) (𝓝 (0 * (-(r : ℂ) * deriv delta2Fun (r : ℂ)))) :=
        hsub_t.mul hlim
      rw [zero_mul] at h1
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with z hz h0
        exfalso; exact inv_ne_zero (sub_ne_zero.mpr hz) h0)]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [div_inv_eq_mul, mul_comm]; simp [div_self hrc0])
  rw [hlim_eq] at hrem
  exact hrem

private lemma Phi_mul_one_sub {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) (x : ℂ) :
    Phi r x * (1 - x / (r : ℂ)) = delta2Fun x := by
  have hr0 : 0 < r := by linarith
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  by_cases hxr : x = (r : ℂ)
  · subst hxr
    simp [div_self hrc0, delta2Fun_root hr_lo hr_hi hQ]
  · rw [Phi_eq_div hxr]
    have h1m : 1 - x / (r : ℂ) ≠ 0 := by
      intro h0
      have := sub_eq_zero.mp h0
      rw [eq_div_iff hrc0] at this
      exact hxr (by simpa using this.symm)
    exact div_mul_cancel₀ _ h1m

private lemma norm_Phi_sub_four_r_le {r : ℝ} (hr_lo : 2575 / 10000 ≤ r)
    (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : ‖x‖ ≤ R0) :
    ‖Phi r x - 4 * (r : ℂ)‖ ≤ 87 / 100 := by
  by_cases hxr : x = (r : ℂ)
  · subst hxr
    have hr0 : 0 < r := by linarith
    have hrR : r < R0 := by norm_num [R0]; linarith
    have hlim := Phi_tendsto_at_r hr_lo hr_hi hQ
    have hval : Phi r (r : ℂ) = -(r : ℂ) * deriv delta2Fun (r : ℂ) := by
      simp [Phi]
    rw [hval]
    refine le_of_tendsto (hlim.sub tendsto_const_nhds).norm ?_
    have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R0 := by
      simp [Metric.mem_ball, dist_zero_right, Complex.norm_real, abs_of_pos hr0, hrR]
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hr_mem), self_mem_nhdsWithin]
      with z hz hzr
    have hz' : ‖z‖ ≤ R0 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have := norm_Phi_sub_four_r_le_of_ne hr_lo hr_hi hQ hz' hzr
    rwa [Phi_eq_div hzr] at this
  · exact norm_Phi_sub_four_r_le_of_ne hr_lo hr_hi hQ hx hxr

private lemma Phi_re_ge {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : ‖x‖ ≤ R0) :
    (16 / 100 : ℝ) ≤ (Phi r x).re := by
  have hb := norm_Phi_sub_four_r_le hr_lo hr_hi hQ hx
  have hre : |(Phi r x - 4 * (r : ℂ)).re| ≤ ‖Phi r x - 4 * (r : ℂ)‖ := Complex.abs_re_le_norm _
  have hsub : (Phi r x - 4 * (r : ℂ)).re = (Phi r x).re - 4 * r := by simp
  rw [hsub] at hre
  have := (abs_le.mp (hre.trans hb)).1
  linarith

private lemma Phi_mem_slitPlane {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : ‖x‖ ≤ R0) :
    Phi r x ∈ Complex.slitPlane :=
  Or.inl (by linarith [Phi_re_ge hr_lo hr_hi hQ hx])

/-- Principal square root of `Phi r x` via `Complex.exp (Complex.log (Phi r x) / 2)`. -/
private noncomputable def sqrtPhi (r : ℝ) (x : ℂ) : ℂ :=
  Complex.exp (Complex.log (Phi r x) / 2)

/-- Principal square root `t(x) = √(1 - x/r)` via `Complex.exp (Complex.log (1 - x/r) / 2)`. -/
private noncomputable def tFun (r : ℝ) (x : ℂ) : ℂ :=
  Complex.exp (Complex.log (1 - x / (r : ℂ)) / 2)

/-- The slit disk `Ω(r) = {x | ‖x‖ < R₀, 1 - x/r ∈ slitPlane}`. -/
private def slitDisk (r : ℝ) : Set ℂ :=
  {x : ℂ | ‖x‖ < R0 ∧ 1 - x / (r : ℂ) ∈ Complex.slitPlane}

private lemma isOpen_slitDisk (r : ℝ) : IsOpen (slitDisk r) := by
  have h1 : IsOpen {x : ℂ | ‖x‖ < R0} := by
    convert Metric.isOpen_ball (x := (0 : ℂ)) (ε := R0) using 1
    ext x; simp [Metric.mem_ball, dist_zero_right]
  have h2 : IsOpen {x : ℂ | 1 - x / (r : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  exact h1.inter h2

private lemma ball_r_subset_slitDisk {r : ℝ} (hr0 : 0 < r) (hrR : r < R0) :
    Metric.ball (0 : ℂ) r ⊆ slitDisk r := by
  intro x hx
  have hxr : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
  refine ⟨hxr.trans hrR, Or.inl ?_⟩
  have hdiv : ‖x / (r : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_one hr0]
    exact hxr
  have hre : (x / (r : ℂ)).re ≤ ‖x / (r : ℂ)‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma slitDisk_ne_r {r : ℝ} (hr0 : 0 < r) {x : ℂ} (hx : x ∈ slitDisk r) : x ≠ (r : ℂ) := by
  intro h
  subst h
  have h0 := hx.2
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  simp [div_self hrc0, Complex.slitPlane] at h0

private lemma sqrtPhi_sq {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : ‖x‖ ≤ R0) :
    sqrtPhi r x ^ 2 = Phi r x := by
  unfold sqrtPhi
  rw [sq, ← Complex.exp_add, add_halves]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (Phi_mem_slitPlane hr_lo hr_hi hQ hx))

private lemma sqrtPhi_ne_zero (r : ℝ) (x : ℂ) : sqrtPhi r x ≠ 0 := Complex.exp_ne_zero _
private lemma tFun_ne_zero (r : ℝ) (x : ℂ) : tFun r x ≠ 0 := Complex.exp_ne_zero _

private lemma tFun_sq {r : ℝ} {x : ℂ} (h1m : 1 - x / (r : ℂ) ≠ 0) :
    tFun r x ^ 2 = 1 - x / (r : ℂ) := by
  unfold tFun
  rw [sq, ← Complex.exp_add, add_halves]
  exact Complex.exp_log h1m

private lemma sqrtPhi_differentiableOn {r : ℝ} (hr_lo : 2575 / 10000 ≤ r)
    (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    DifferentiableOn ℂ (sqrtPhi r) (Metric.ball 0 R0) := by
  intro x hx
  have hx' : ‖x‖ ≤ R0 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  have hPhi := Phi_differentiableOn hr_lo hr_hi hQ x hx
  have hlog : DifferentiableAt ℂ Complex.log (Phi r x) :=
    Complex.differentiableAt_log (Phi_mem_slitPlane hr_lo hr_hi hQ hx')
  have hcomp : DifferentiableWithinAt ℂ (fun z => Complex.log (Phi r z) / 2)
      (Metric.ball 0 R0) x := (hlog.comp_differentiableWithinAt x hPhi).div_const 2
  exact hcomp.cexp

private lemma tFun_differentiableOn (r : ℝ) :
    DifferentiableOn ℂ (tFun r) (slitDisk r) := by
  intro x hx
  have hlin : DifferentiableWithinAt ℂ (fun z => 1 - z / (r : ℂ)) (slitDisk r) x := by fun_prop
  have hlog : DifferentiableAt ℂ Complex.log (1 - x / (r : ℂ)) :=
    Complex.differentiableAt_log hx.2
  exact ((hlog.comp_differentiableWithinAt x hlin).div_const 2).cexp

private lemma deriv_tFun {r : ℝ} (hr0 : 0 < r) {x : ℂ} (hx : x ∈ slitDisk r) :
    HasDerivAt (tFun r) (-(1 / (2 * (r : ℂ) * tFun r x))) x := by
  have hlin : HasDerivAt (fun z : ℂ => 1 - z / (r : ℂ)) (-(1 / (r : ℂ))) x := by
    have h0 := (hasDerivAt_const x (1 : ℂ)).sub ((hasDerivAt_id x).div_const (r : ℂ))
    have heq : (0 : ℂ) - 1 / (r : ℂ) = -(1 / (r : ℂ)) := by ring
    rwa [heq] at h0
  have hlog : HasDerivAt Complex.log (1 - x / (r : ℂ))⁻¹ (1 - x / (r : ℂ)) :=
    Complex.hasDerivAt_log hx.2
  have hcomp := (hlog.comp x hlin).div_const 2
  have hexp := hcomp.cexp
  have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hx.2
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have ht0 : tFun r x ≠ 0 := tFun_ne_zero r x
  have hsq : tFun r x ^ 2 = 1 - x / (r : ℂ) := tFun_sq h1m
  have hval : cexp (Complex.log (1 - x / (r : ℂ)) / 2) * ((1 - x / (r : ℂ))⁻¹ * -(1 / (r : ℂ)) / 2) =
      -(1 / (2 * (r : ℂ) * tFun r x)) := by
    change tFun r x * ((1 - x / (r : ℂ))⁻¹ * -(1 / (r : ℂ)) / 2) = _
    rw [← hsq]
    field_simp [hrc0, ht0]
  dsimp only [Function.comp_apply] at hexp
  rw [hval] at hexp
  exact hexp

private lemma Phi_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    Phi r 0 = 1 := by
  have h := Phi_mul_one_sub hr_lo hr_hi hQ 0
  simp [delta2Fun, p1Fun, p0Fun, vFun_zero] at h
  exact h

private lemma sqrtPhi_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    sqrtPhi r 0 = 1 := by
  simp [sqrtPhi, Phi_zero hr_lo hr_hi hQ]

private lemma tFun_zero (r : ℝ) : tFun r 0 = 1 := by
  simp [tFun]

/-- The quadratic root `w₀(x) = (-p₁(x) + √Φ(x) · t(x)) / 2`, equal to `1` at `x = 0`. -/
private noncomputable def w0Fun (r : ℝ) (x : ℂ) : ℂ :=
  (-p1Fun x + sqrtPhi r x * tFun r x) / 2

/-- The main analytic branch `Y₀(x) = 1 / w₀(x)` on the slit disk `Ω(r)`. -/
private noncomputable def Y0Fun (r : ℝ) (x : ℂ) : ℂ :=
  (w0Fun r x)⁻¹

private lemma w0Fun_sq {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) :
    w0Fun r x ^ 2 + p1Fun x * w0Fun r x + p0Fun x = 0 := by
  have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hx.2
  have hsq : (sqrtPhi r x * tFun r x) ^ 2 = delta2Fun x := by
    rw [mul_pow, sqrtPhi_sq hr_lo hr_hi hQ hx.1.le, tFun_sq h1m, Phi_mul_one_sub hr_lo hr_hi hQ x]
  unfold w0Fun
  have h1 : ((-p1Fun x + sqrtPhi r x * tFun r x) / 2) ^ 2 +
      p1Fun x * ((-p1Fun x + sqrtPhi r x * tFun r x) / 2) + p0Fun x =
      ((sqrtPhi r x * tFun r x) ^ 2 - ((p1Fun x) ^ 2 - 4 * p0Fun x)) / 4 := by ring
  rw [h1, hsq, delta2Fun, sub_self, zero_div]

private lemma w0Fun_ne_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) :
    w0Fun r x ≠ 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [w0Fun, p1Fun, vFun_zero, sqrtPhi_zero hr_lo hr_hi hQ, tFun_zero]
  · intro h0
    have hq := w0Fun_sq hr_lo hr_hi hQ hx
    rw [h0] at hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add] at hq
    have hp0 : p0Fun x ≠ 0 := div_ne_zero hx0 (one_sub_vFun_ne_zero hx.1.le)
    exact hp0 hq

private lemma Y0Fun_quad {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) :
    1 + p1Fun x * Y0Fun r x + p0Fun x * Y0Fun r x ^ 2 = 0 := by
  have hw := w0Fun_ne_zero hr_lo hr_hi hQ hx
  have hq := w0Fun_sq hr_lo hr_hi hQ hx
  unfold Y0Fun
  field_simp [hw]
  linear_combination hq

private lemma P0_Y0Fun {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) :
    P0 x (Y0Fun r x) = 0 := by
  rw [P0_factor hx.1.le, Y0Fun_quad hr_lo hr_hi hQ hx, mul_zero]

private lemma Y0Fun_eq_near_r {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) (hx0 : x ≠ 0) :
    Y0Fun r x = (-p1Fun x - sqrtPhi r x * tFun r x) / (2 * p0Fun x) := by
  have hp0 : p0Fun x ≠ 0 := div_ne_zero hx0 (one_sub_vFun_ne_zero hx.1.le)
  have hw : w0Fun r x ≠ 0 := w0Fun_ne_zero hr_lo hr_hi hQ hx
  have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hx.2
  have hsq : (sqrtPhi r x * tFun r x) ^ 2 = delta2Fun x := by
    rw [mul_pow, sqrtPhi_sq hr_lo hr_hi hQ hx.1.le, tFun_sq h1m, Phi_mul_one_sub hr_lo hr_hi hQ x]
  unfold Y0Fun
  apply inv_eq_of_mul_eq_one_right
  unfold w0Fun
  have h1 : (-p1Fun x + sqrtPhi r x * tFun r x) / 2 *
      ((-p1Fun x - sqrtPhi r x * tFun r x) / (2 * p0Fun x)) =
      ((p1Fun x) ^ 2 - (sqrtPhi r x * tFun r x) ^ 2) / (4 * p0Fun x) := by ring
  rw [h1, hsq, delta2Fun]
  field_simp [hp0]
  ring

private lemma P0y_Y0Fun {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) :
    P0y x (Y0Fun r x) = (1 - w3Fun x * Y0Fun r x) * sqrtPhi r x * tFun r x := by
  have h1v : 1 - vFun x ≠ 0 := one_sub_vFun_ne_zero hx.1.le
  have hu := uFun_eq hx.1.le
  have hq := Y0Fun_quad hr_lo hr_hi hQ hx
  have hw : w0Fun r x ≠ 0 := w0Fun_ne_zero hr_lo hr_hi hQ hx
  -- Express `P0y` in terms of `w3Fun`, `p1Fun`, `p0Fun`
  have hc1 : 1 - x ^ 2 - x ^ 3 = w3Fun x - p1Fun x := by unfold w3Fun p1Fun uFun; ring
  have hc2 : -x + x ^ 2 + x ^ 3 = w3Fun x * p1Fun x - p0Fun x := by
    have h1 : (-x + x ^ 2 + x ^ 3 - (w3Fun x * p1Fun x - p0Fun x)) * (1 - vFun x) =
        x * (x ^ 3 * (uFun x) ^ 3 - x * (1 - x ^ 2 - x ^ 3) * (uFun x) ^ 2 +
          (1 - x - x ^ 2) * uFun x + 1) := by
      unfold w3Fun p1Fun p0Fun uFun; field_simp [h1v]; ring
    rw [hu, mul_zero] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h1v)
  have hc3 : -x ^ 3 = w3Fun x * p0Fun x := by
    unfold w3Fun p0Fun uFun; field_simp [h1v]; ring
  have hpy : P0y x (Y0Fun r x) =
      -(1 - w3Fun x * Y0Fun r x) * (p1Fun x + 2 * p0Fun x * Y0Fun r x) := by
    have hpoly : P0y x (Y0Fun r x) +
        (1 - w3Fun x * Y0Fun r x) * (p1Fun x + 2 * p0Fun x * Y0Fun r x) =
        w3Fun x * (1 + p1Fun x * Y0Fun r x + p0Fun x * Y0Fun r x ^ 2) := by
      unfold P0y
      have h3 : -3 * x ^ 3 = 3 * (-x ^ 3) := by ring
      rw [h3, hc1, hc2, hc3]
      ring
    rw [hq, mul_zero] at hpoly
    linear_combination hpoly
  have hlin : p1Fun x + 2 * p0Fun x * Y0Fun r x = -(sqrtPhi r x * tFun r x) := by
    have hst : sqrtPhi r x * tFun r x = 2 * w0Fun r x + p1Fun x := by
      unfold w0Fun; ring
    have hmul : (p1Fun x + 2 * p0Fun x * Y0Fun r x + sqrtPhi r x * tFun r x) * w0Fun r x = 0 := by
      rw [hst]
      change (p1Fun x + 2 * p0Fun x * (w0Fun r x)⁻¹ + (2 * w0Fun r x + p1Fun x)) * w0Fun r x = 0
      have h1 : (p1Fun x + 2 * p0Fun x * (w0Fun r x)⁻¹ + (2 * w0Fun r x + p1Fun x)) * w0Fun r x =
          2 * (w0Fun r x ^ 2 + p1Fun x * w0Fun r x + p0Fun x) := by
        field_simp [hw]; ring
      rw [h1, w0Fun_sq hr_lo hr_hi hQ hx, mul_zero]
    linear_combination (mul_eq_zero.mp hmul).resolve_right hw
  rw [hpy, hlin]
  ring

private lemma one_sub_w3_Y0_ne_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) :
    1 - w3Fun x * Y0Fun r x ≠ 0 := by
  intro h0
  by_cases hx0 : x = 0
  · subst hx0
    simp [w3Fun] at h0
  · have hw := w0Fun_ne_zero hr_lo hr_hi hQ hx
    have hweq : w3Fun x = w0Fun r x := by
      unfold Y0Fun at h0
      have h1 : w3Fun x * (w0Fun r x)⁻¹ = 1 := by linear_combination -h0
      have h2 := congrArg (· * w0Fun r x) h1
      simpa [mul_assoc, inv_mul_cancel₀ hw] using h2
    have hq3 : w3Fun x ^ 2 + p1Fun x * w3Fun x + p0Fun x = 0 := by
      rw [hweq]; exact w0Fun_sq hr_lo hr_hi hQ hx
    have hfac := cubic_discrim_factor hx.1.le
    rw [hq3] at hfac
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hfac
    have hx2 : -x ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hx0)
    have h1x2 : 1 + x ^ 2 ≠ 0 := by
      intro h1
      have : ‖x ^ 2‖ = 1 := by
        have : x ^ 2 = -1 := by linear_combination h1
        rw [this, norm_neg, norm_one]
      rw [norm_pow] at this
      have hxR : ‖x‖ < R0 := hx.1
      have : ‖x‖ ^ 2 < R0 ^ 2 := by nlinarith [norm_nonneg x]
      norm_num [R0] at this; linarith
    have hqx : 3 * x ^ 8 + 8 * x ^ 7 + 5 * x ^ 6 + 2 * x ^ 5 +
        5 * x ^ 4 - 12 * x ^ 3 + 10 * x ^ 2 + 2 * x - 1 = 0 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exfalso; rcases mul_eq_zero.mp h1 with h1a | h1b
        · exact hx2 h1a
        · exact h1x2 h1b
      · exact h2
    have hr0 : 0 < r := by linarith
    have hr30 : r ≤ 0.30 := by linarith
    have hx30 : ‖x‖ ≤ 0.30 := by have := hx.1; norm_num [R0] at this; linarith
    have hxr := OMA.R_oeis_a243366_R1.only_dominant_root r hr0 hr30 hQ x hx30 hqx
    exact slitDisk_ne_r hr0 hx hxr

private lemma P0y_Y0Fun_ne_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ slitDisk r) :
    P0y x (Y0Fun r x) ≠ 0 := by
  rw [P0y_Y0Fun hr_lo hr_hi hQ hx]
  exact mul_ne_zero (mul_ne_zero (one_sub_w3_Y0_ne_zero hr_lo hr_hi hQ hx) (sqrtPhi_ne_zero r x))
    (tFun_ne_zero r x)

private lemma Y0Fun_differentiableOn {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    DifferentiableOn ℂ (Y0Fun r) (slitDisk r) := by
  have hsub : slitDisk r ⊆ Metric.ball 0 R0 := fun z hz => by
    simpa [Metric.mem_ball, dist_zero_right] using hz.1
  intro x hx
  have hv := (vFun_differentiableOn.mono hsub) x hx
  have hp1 : DifferentiableWithinAt ℂ p1Fun (slitDisk r) x := by
    unfold p1Fun; fun_prop (disch := assumption)
  have hsp := (sqrtPhi_differentiableOn hr_lo hr_hi hQ).mono hsub x hx
  have ht := tFun_differentiableOn r x hx
  have hw0 : DifferentiableWithinAt ℂ (w0Fun r) (slitDisk r) x := by
    unfold w0Fun; exact (hp1.neg.add (hsp.mul ht)).div_const 2
  exact hw0.inv (w0Fun_ne_zero hr_lo hr_hi hQ hx)

/-! ## Section 3: Recursive column functions `Y_k`, formal-to-analytic bridge, and Puiseux form -/

/-- Square convolution `[u^m] Y^2` for a sequence `Y : ℕ → R`. -/
private def sqCoeff {R : Type*} [CommRing R] (Y : ℕ → R) (m : ℕ) : R :=
  ∑ i ∈ Finset.range (m + 1), Y i * Y (m - i)

/-- Remainder of `[u^m] Y^2` excluding `i = 0` and `i = m` (valid for `m ≥ 1`). -/
private def sqRem {R : Type*} [CommRing R] (Y : ℕ → R) (m : ℕ) : R :=
  ∑ i ∈ Finset.Ioo 0 m, Y i * Y (m - i)

/-- Cube convolution `[u^m] Y^3` for a sequence `Y : ℕ → R`. -/
private def cuCoeff {R : Type*} [CommRing R] (Y : ℕ → R) (m : ℕ) : R :=
  ∑ i ∈ Finset.range (m + 1), Y i * sqCoeff Y (m - i)

/-- Remainder of `[u^m] Y^3` excluding the `3 * Y 0 ^ 2 * Y m` term (valid for `m ≥ 1`). -/
private def cuRem {R : Type*} [CommRing R] (Y : ℕ → R) (m : ℕ) : R :=
  Y 0 * sqRem Y m + ∑ i ∈ Finset.Ioo 0 m, Y i * sqCoeff Y (m - i)

private lemma sqCoeff_eq_add_sqRem {R : Type*} [CommRing R] (Y : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    sqCoeff Y m = 2 * Y 0 * Y m + sqRem Y m := by
  unfold sqCoeff sqRem
  have h1 : Finset.range (m + 1) = insert m (Finset.range m) := Finset.range_add_one
  rw [h1, Finset.sum_insert Finset.notMem_range_self, Nat.sub_self]
  have h2 : Finset.range m = insert 0 (Finset.Ioo 0 m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h2, Finset.sum_insert (by simp), Nat.sub_zero]
  ring

private lemma cuCoeff_eq_add_cuRem {R : Type*} [CommRing R] (Y : ℕ → R) {m : ℕ} (hm : 1 ≤ m) :
    cuCoeff Y m = 3 * Y 0 ^ 2 * Y m + cuRem Y m := by
  unfold cuCoeff cuRem
  have h1 : Finset.range (m + 1) = insert m (Finset.range m) := Finset.range_add_one
  rw [h1, Finset.sum_insert Finset.notMem_range_self, Nat.sub_self]
  have h2 : Finset.range m = insert 0 (Finset.Ioo 0 m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h2, Finset.sum_insert (by simp), Nat.sub_zero]
  have hsq0 : sqCoeff Y 0 = Y 0 * Y 0 := by simp [sqCoeff]
  rw [hsq0, sqCoeff_eq_add_sqRem Y hm]
  ring

/-- Structurally recursive prefix of the column analytic functions `Y_0, ..., Y_k`. -/
private noncomputable def YkPrefix (r : ℝ) : ℕ → ℕ → ℂ → ℂ
  | 0 => fun i x => if i = 0 then Y0Fun r x else 0
  | k + 1 =>
      let prev := YkPrefix r k
      fun i x =>
        if i ≤ k then prev i x
        else if i = k + 1 then
          -((-x ^ 3 * cuRem (fun j => prev j x) (k + 1) +
            (-x + x ^ 2 + x ^ 3) * sqRem (fun j => prev j x) (k + 1)) +
            (x ^ 3 * cuCoeff (fun j => prev j x) k -
              (x ^ 2 + x ^ 3) * sqCoeff (fun j => prev j x) k +
              (x ^ 2 + x ^ 3) * prev k x)) / P0y x (Y0Fun r x)
        else 0

/-- The `k`-th column analytic function `Y_k(x)` on `Ω(r)`. -/
private noncomputable def Yk (r : ℝ) (k : ℕ) (x : ℂ) : ℂ := YkPrefix r k k x

private lemma YkPrefix_eq_Yk (r : ℝ) {m i : ℕ} (hi : i ≤ m) (x : ℂ) :
    YkPrefix r m i x = Yk r i x := by
  induction m with
  | zero =>
    have : i = 0 := Nat.le_zero.mp hi
    subst this; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      show (if i ≤ m then YkPrefix r m i x else _) = Yk r i x
      rw [if_pos him]
      exact ih him
    · rfl

private lemma Yk_zero (r : ℝ) (x : ℂ) : Yk r 0 x = Y0Fun r x := by
  simp [Yk, YkPrefix]

private lemma Yk_succ (r : ℝ) (k : ℕ) (x : ℂ) :
    Yk r (k + 1) x =
      -((-x ^ 3 * cuRem (fun j => Yk r j x) (k + 1) +
        (-x + x ^ 2 + x ^ 3) * sqRem (fun j => Yk r j x) (k + 1)) +
        (x ^ 3 * cuCoeff (fun j => Yk r j x) k -
          (x ^ 2 + x ^ 3) * sqCoeff (fun j => Yk r j x) k +
          (x ^ 2 + x ^ 3) * Yk r k x)) / P0y x (Y0Fun r x) := by
  have hlt : ∀ j < k + 1, YkPrefix r k j x = Yk r j x := fun j hj =>
    YkPrefix_eq_Yk r (Nat.lt_succ_iff.mp hj) x
  have hle : ∀ j ≤ k, YkPrefix r k j x = Yk r j x := fun j hj => YkPrefix_eq_Yk r hj x
  have h0 : Yk r (k + 1) x =
      -((-x ^ 3 * cuRem (fun j => YkPrefix r k j x) (k + 1) +
        (-x + x ^ 2 + x ^ 3) * sqRem (fun j => YkPrefix r k j x) (k + 1)) +
        (x ^ 3 * cuCoeff (fun j => YkPrefix r k j x) k -
          (x ^ 2 + x ^ 3) * sqCoeff (fun j => YkPrefix r k j x) k +
          (x ^ 2 + x ^ 3) * YkPrefix r k k x)) / P0y x (Y0Fun r x) := by
    simp [Yk, YkPrefix]
  rw [h0]
  have h2 : sqRem (fun j => YkPrefix r k j x) (k + 1) = sqRem (fun j => Yk r j x) (k + 1) := by
    unfold sqRem; refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only; have := Finset.mem_Ioo.mp hi; rw [hlt i this.2, hlt (k + 1 - i) (by omega)]
  have h4 : ∀ m ≤ k, sqCoeff (fun j => YkPrefix r k j x) m = sqCoeff (fun j => Yk r j x) m := by
    intro m hm
    unfold sqCoeff; refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only; have hi' := Finset.mem_range.mp hi
    rw [hle i (by omega), hle (m - i) (by omega)]
  have h1 : cuRem (fun j => YkPrefix r k j x) (k + 1) = cuRem (fun j => Yk r j x) (k + 1) := by
    unfold cuRem
    dsimp only
    rw [hlt 0 (Nat.succ_pos k), h2]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_Ioo.mp hi
    rw [hlt i this.2, h4 (k + 1 - i) (by omega)]
  have h3 : cuCoeff (fun j => YkPrefix r k j x) k = cuCoeff (fun j => Yk r j x) k := by
    unfold cuCoeff; refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only; have hi' := Finset.mem_range.mp hi
    rw [hle i (by omega), h4 (k - i) (by omega)]
  rw [h1, h2, h3, h4 k le_rfl, hle k le_rfl]

private lemma Yk_succ_eq {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    (k : ℕ) {x : ℂ} (hx : x ∈ slitDisk r) :
    P0y x (Y0Fun r x) * Yk r (k + 1) x +
      (-x ^ 3 * cuRem (fun i => Yk r i x) (k + 1) +
        (-x + x ^ 2 + x ^ 3) * sqRem (fun i => Yk r i x) (k + 1)) +
      (x ^ 3 * cuCoeff (fun i => Yk r i x) k -
        (x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) k +
        (x ^ 2 + x ^ 3) * Yk r k x) = 0 := by
  have hpy : P0y x (Y0Fun r x) ≠ 0 := P0y_Y0Fun_ne_zero hr_lo hr_hi hQ hx
  rw [Yk_succ, mul_div_cancel₀ _ hpy]
  ring

private lemma Yk_alg_eq {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    (k : ℕ) {x : ℂ} (hx : x ∈ slitDisk r) :
    (-x ^ 3 * cuCoeff (fun i => Yk r i x) k +
      (-x + x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) k +
      (1 - x ^ 2 - x ^ 3) * Yk r k x - (if k = 0 then (1 : ℂ) else 0)) +
    (if k = 0 then (0 : ℂ) else
      x ^ 3 * cuCoeff (fun i => Yk r i x) (k - 1) -
      (x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) (k - 1) +
      (x ^ 2 + x ^ 3) * Yk r (k - 1) x) = 0 := by
  cases k with
  | zero =>
    simp only [↓reduceIte, add_zero]
    have hsq : sqCoeff (fun i => Yk r i x) 0 = Y0Fun r x ^ 2 := by
      simp [sqCoeff, Yk_zero, sq]
    have hcu : cuCoeff (fun i => Yk r i x) 0 = Y0Fun r x ^ 3 := by
      simp [cuCoeff, sqCoeff, Yk_zero, pow_succ]; ring
    rw [hsq, hcu, Yk_zero]
    exact P0_Y0Fun hr_lo hr_hi hQ hx
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
      Nat.add_sub_cancel]
    have hcu := cuCoeff_eq_add_cuRem (fun i => Yk r i x) (Nat.succ_pos k)
    have hsq := sqCoeff_eq_add_sqRem (fun i => Yk r i x) (Nat.succ_pos k)
    have hrec := Yk_succ_eq hr_lo hr_hi hQ k hx
    rw [hcu, hsq, Yk_zero]
    unfold P0y at hrec
    linear_combination hrec

private lemma Yk_differentiableOn {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    ∀ k : ℕ, DifferentiableOn ℂ (Yk r k) (slitDisk r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have h0 : Yk r 0 = Y0Fun r := funext (Yk_zero r)
      rw [h0]
      exact Y0Fun_differentiableOn hr_lo hr_hi hQ
    | succ k =>
      have hprev : ∀ i ≤ k, DifferentiableOn ℂ (Yk r i) (slitDisk r) := fun i hi =>
        ih i (Nat.lt_succ_of_le hi)
      have hsqCoeff : ∀ m ≤ k, DifferentiableOn ℂ
          (fun x => sqCoeff (fun i => Yk r i x) m) (slitDisk r) := by
        intro m hm
        unfold sqCoeff
        refine DifferentiableOn.fun_sum fun i hi => ?_
        have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact (hprev i hi').mul (hprev (m - i) (by omega))
      have hcuCoeff : DifferentiableOn ℂ
          (fun x => cuCoeff (fun i => Yk r i x) k) (slitDisk r) := by
        unfold cuCoeff
        refine DifferentiableOn.fun_sum fun i hi => ?_
        have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact (hprev i hi').mul (hsqCoeff (k - i) (by omega))
      have hsqRem : DifferentiableOn ℂ
          (fun x => sqRem (fun i => Yk r i x) (k + 1)) (slitDisk r) := by
        unfold sqRem
        refine DifferentiableOn.fun_sum fun i hi => ?_
        have hi1 : 0 < i := (Finset.mem_Ioo.mp hi).1
        have hi2 : i < k + 1 := (Finset.mem_Ioo.mp hi).2
        exact (hprev i (by omega)).mul (hprev (k + 1 - i) (by omega))
      have hcuRem : DifferentiableOn ℂ
          (fun x => cuRem (fun i => Yk r i x) (k + 1)) (slitDisk r) := by
        unfold cuRem
        refine ((hprev 0 (Nat.zero_le k)).mul hsqRem).add ?_
        refine DifferentiableOn.fun_sum fun i hi => ?_
        have hi1 : 0 < i := (Finset.mem_Ioo.mp hi).1
        have hi2 : i < k + 1 := (Finset.mem_Ioo.mp hi).2
        exact (hprev i (by omega)).mul (hsqCoeff (k + 1 - i) (by omega))
      have hY0 := Y0Fun_differentiableOn hr_lo hr_hi hQ
      have hP0y : DifferentiableOn ℂ (fun x => P0y x (Y0Fun r x)) (slitDisk r) := by
        intro x hx
        have h0 := hY0 x hx
        unfold P0y; fun_prop (disch := assumption)
      have heq_fn : Yk r (k + 1) = fun z =>
          -((-z ^ 3 * cuRem (fun i => Yk r i z) (k + 1) +
            (-z + z ^ 2 + z ^ 3) * sqRem (fun i => Yk r i z) (k + 1)) +
            (z ^ 3 * cuCoeff (fun i => Yk r i z) k -
              (z ^ 2 + z ^ 3) * sqCoeff (fun i => Yk r i z) k +
              (z ^ 2 + z ^ 3) * Yk r k z)) / P0y z (Y0Fun r z) := funext (Yk_succ r k)
      rw [heq_fn]
      intro x hx
      have hnum : DifferentiableWithinAt ℂ
          (fun z => -((-z ^ 3 * cuRem (fun i => Yk r i z) (k + 1) +
            (-z + z ^ 2 + z ^ 3) * sqRem (fun i => Yk r i z) (k + 1)) +
            (z ^ 3 * cuCoeff (fun i => Yk r i z) k -
              (z ^ 2 + z ^ 3) * sqCoeff (fun i => Yk r i z) k +
              (z ^ 2 + z ^ 3) * Yk r k z))) (slitDisk r) x := by
        have h1 := hcuRem x hx
        have h2 := hsqRem x hx
        have h3 := hcuCoeff x hx
        have h4 := hsqCoeff k le_rfl x hx
        have h5 := hprev k le_rfl x hx
        fun_prop (disch := assumption)
      exact hnum.div (hP0y x hx) (P0y_Y0Fun_ne_zero hr_lo hr_hi hQ hx)

/-- Taylor power series of a function `f : ℂ → ℂ` at `0`. -/
private noncomputable def taylorPS (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ))

private lemma taylorPS_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorPS f) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  simp [taylorPS]

private lemma taylorPS_zero : taylorPS (fun _ => 0) = 0 := by
  ext n; simp [taylorPS_coeff]

private lemma taylorPS_const (c : ℂ) : taylorPS (fun _ => c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp [taylorPS_coeff]
  | succ n => simp [taylorPS_coeff, iteratedDeriv_const]

private lemma taylorPS_id : taylorPS id = PowerSeries.X := by
  ext n
  match n with
  | 0 => simp [taylorPS_coeff]
  | 1 => simp [taylorPS_coeff]
  | n + 2 =>
    rw [taylorPS_coeff, iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (id : ℂ → ℂ) = fun _ => 1 := by ext z; simp
    rw [hd]
    have hd2 : deriv (fun _ : ℂ => (1 : ℂ)) = (0 : ℂ → ℂ) := by ext z; simp
    rw [hd2, iteratedDeriv_const_zero, zero_div]
    simp [PowerSeries.coeff_X]

private lemma taylorPS_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorPS f = taylorPS g := by
  ext n
  rw [taylorPS_coeff, taylorPS_coeff, h.iteratedDeriv_eq n]

private lemma taylorPS_add {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    taylorPS (fun x => f x + g x) = taylorPS f + taylorPS g := by
  ext n
  rw [taylorPS_coeff, map_add, taylorPS_coeff, taylorPS_coeff]
  change iteratedDeriv n (f + g) 0 / _ = _
  rw [iteratedDeriv_add (hf.of_le (by simp)) (hg.of_le (by simp)), add_div]

private lemma taylorPS_neg {f : ℂ → ℂ} :
    taylorPS (fun x => -f x) = -taylorPS f := by
  ext n
  rw [taylorPS_coeff, map_neg, taylorPS_coeff]
  change iteratedDeriv n (-f) 0 / _ = _
  rw [iteratedDeriv_neg, neg_div]

private lemma taylorPS_sub {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    taylorPS (fun x => f x - g x) = taylorPS f - taylorPS g := by
  simpa [sub_eq_add_neg, taylorPS_neg] using taylorPS_add hf hg.neg

private lemma taylorPS_mul {f g : ℂ → ℂ} (hf : ContDiffAt ℂ ⊤ f 0) (hg : ContDiffAt ℂ ⊤ g 0) :
    taylorPS (fun x => f x * g x) = taylorPS f * taylorPS g := by
  ext n
  rw [taylorPS_coeff, PowerSeries.coeff_mul]
  change iteratedDeriv n (f * g) 0 / _ = _
  rw [iteratedDeriv_mul (hf.of_le (by simp)) (hg.of_le (by simp))]
  rw [Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (taylorPS f) * PowerSeries.coeff j (taylorPS g))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [taylorPS_coeff, taylorPS_coeff]
  have hfac : (n.choose i : ℂ) * ((i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    have hnat : n.choose i * (i.factorial * (n - i).factorial) = n.factorial := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hin
    exact_mod_cast hnat
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hsf : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp [hnf, hif, hsf]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0) * hfac

private lemma taylorPS_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiffAt ℂ ⊤ (f i) 0) :
    taylorPS (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, taylorPS (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using taylorPS_zero
  | insert a s ha ih =>
    have hfa : ContDiffAt ℂ ⊤ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℂ ⊤ (fun x => ∑ i ∈ s, f i x) 0 :=
      ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [taylorPS_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma contDiffAt_of_differentiableOn_slitDisk {r : ℝ} (hr0 : 0 < r) (hrR : r < R0)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (slitDisk r)) : ContDiffAt ℂ ⊤ f 0 := by
  have h0 : (0 : ℂ) ∈ slitDisk r := ball_r_subset_slitDisk hr0 hrR (Metric.mem_ball_self hr0)
  exact (hf.analyticAt ((isOpen_slitDisk r).mem_nhds h0)).contDiffAt

private lemma map_cubic_poly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v x y : R) :
    f (v * x ^ 3 * y ^ 3 - (x + v * (x ^ 2 + x ^ 3)) * y ^ 2 +
        (1 + v * (x ^ 2 + x ^ 3)) * y - 1) =
    f v * f x ^ 3 * f y ^ 3 - (f x + f v * (f x ^ 2 + f x ^ 3)) * f y ^ 2 +
        (1 + f v * (f x ^ 2 + f x ^ 3)) * f y - 1 := by
  simp only [map_sub, map_add, map_mul, map_pow, map_one]

/-- Bridge: `((coeff k (coeff n Y) : ℚ) : ℂ)` equals the `n`-th Taylor coefficient of `Yk r k` at `0`. -/
private lemma coeff_Y_eq_taylor {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    (Y : PowerSeries (PowerSeries ℚ))
    (hY : let v := (PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℚ) :
        PowerSeries (PowerSeries ℚ))
      v * PowerSeries.X ^ 3 * Y ^ 3 - (PowerSeries.X + v * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) *
        Y ^ 2 + (1 + v * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Y - 1 = 0) :
    ∀ n k : ℕ, ((PowerSeries.coeff k (PowerSeries.coeff n Y) : ℚ) : ℂ) =
      iteratedDeriv n (Yk r k) 0 / (n.factorial : ℂ) := by
  have hr0 : 0 < r := by linarith
  have hrR : r < R0 := by norm_num [R0]; linarith
  -- Lift `Y` to `PowerSeries (PowerSeries ℂ)`
  let φ : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (Rat.castHom ℂ)
  let Φ : PowerSeries (PowerSeries ℚ) →+* PowerSeries (PowerSeries ℂ) := PowerSeries.map φ
  let YC : PowerSeries (PowerSeries ℂ) := Φ Y
  let vC : PowerSeries (PowerSeries ℂ) := PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℂ)
  have hYC : vC * PowerSeries.X ^ 3 * YC ^ 3 -
      (PowerSeries.X + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * YC ^ 2 +
      (1 + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * YC - 1 = 0 := by
    have h0 : Φ ((PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℚ) :
        PowerSeries (PowerSeries ℚ)) * PowerSeries.X ^ 3 * Y ^ 3 -
      (PowerSeries.X + (PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℚ) :
        PowerSeries (PowerSeries ℚ)) * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Y ^ 2 +
      (1 + (PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℚ) :
        PowerSeries (PowerSeries ℚ)) * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Y - 1) = Φ 0 :=
      congrArg Φ hY
    have hX : Φ PowerSeries.X = PowerSeries.X := PowerSeries.map_X φ
    have hvC : Φ (PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℚ)) = vC := by
      change PowerSeries.map φ (PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℚ)) = vC
      rw [PowerSeries.map_C]
      congr 1
      change PowerSeries.map (Rat.castHom ℂ) (PowerSeries.X - 1) = PowerSeries.X - 1
      rw [map_sub, PowerSeries.map_X, map_one]
    rw [map_cubic_poly, map_zero, hX, hvC] at h0
    exact h0
  -- Construct `Z : PowerSeries (PowerSeries ℂ)` from the Taylor coefficients of `Yk r k`
  let Z : PowerSeries (PowerSeries ℂ) :=
    PowerSeries.mk (fun n => PowerSeries.mk (fun k => PowerSeries.coeff n (taylorPS (Yk r k))))
  -- Helper: extracting the `u^k`-series of `Z`, `Z^2`, `Z^3`
  let col (F : PowerSeries (PowerSeries ℂ)) (k : ℕ) : PowerSeries ℂ :=
    PowerSeries.mk (fun n => PowerSeries.coeff k (PowerSeries.coeff n F))
  have hcol_Z : ∀ k, col Z k = taylorPS (Yk r k) := by
    intro k; ext n; simp [col, Z]
  have hcol_add : ∀ F G k, col (F + G) k = col F k + col G k := by
    intro F G k; ext n; simp [col]
  have hcol_sub : ∀ F G k, col (F - G) k = col F k - col G k := by
    intro F G k; ext n; simp [col]
  have hcol_X_mul : ∀ F k, col (PowerSeries.X * F) k = PowerSeries.X * col F k := by
    intro F k; ext n
    cases n with
    | zero => simp [col]
    | succ n => simp [col, PowerSeries.coeff_succ_X_mul]
  have hcol_mul : ∀ F G k, col (F * G) k =
      ∑ i ∈ Finset.range (k + 1), col F i * col G (k - i) := by
    intro F G k; ext n
    dsimp only [col]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_sum]
    have hlhs : ∀ p : ℕ × ℕ,
        PowerSeries.coeff k (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G) =
        ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i (PowerSeries.coeff p.1 F) *
          PowerSeries.coeff (k - i) (PowerSeries.coeff p.2 G) := by
      intro p
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.coeff p.1 F) *
        PowerSeries.coeff j (PowerSeries.coeff p.2 G))]
    simp_rw [hlhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  have hcol_sqZ : ∀ k, col (Z ^ 2) k = sqCoeff (fun i => taylorPS (Yk r i)) k := by
    intro k
    rw [sq, hcol_mul]
    simp [sqCoeff, hcol_Z]
  have hcol_cuZ : ∀ k, col (Z ^ 3) k = cuCoeff (fun i => taylorPS (Yk r i)) k := by
    intro k
    rw [pow_succ', hcol_mul]
    simp [cuCoeff, hcol_Z, hcol_sqZ]
  have hcol_vC_mul : ∀ F k, col (vC * F) k =
      (if k = 0 then 0 else col F (k - 1)) - col F k := by
    intro F k; ext n
    have hcoeff : PowerSeries.coeff n (vC * F) = (PowerSeries.X - 1) * PowerSeries.coeff n F := by
      rw [show vC = PowerSeries.C (PowerSeries.X - 1 : PowerSeries ℂ) from rfl, PowerSeries.coeff_C_mul]
    dsimp only [col]
    rw [PowerSeries.coeff_mk, hcoeff, sub_mul, one_mul, map_sub]
    cases k with
    | zero => simp
    | succ k => simp [PowerSeries.coeff_succ_X_mul]
  -- Prove `Z` satisfies the cubic equation by comparing each `col _ k` with `taylorPS 0 = 0`
  have hZ : vC * PowerSeries.X ^ 3 * Z ^ 3 -
      (PowerSeries.X + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Z ^ 2 +
      (1 + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Z - 1 = 0 := by
    -- Express the LHS as `P0 + (vC + 1) Q0`? Simply check `col LHS k = 0` for all `k`!
    suffices hcol0 : ∀ k, col (vC * PowerSeries.X ^ 3 * Z ^ 3 -
        (PowerSeries.X + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Z ^ 2 +
        (1 + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Z - 1) k = 0 by
      ext n k
      have := congrArg (PowerSeries.coeff n) (hcol0 k)
      simpa [col] using this
    intro k
    have hYk_cd : ∀ i, ContDiffAt ℂ ⊤ (Yk r i) 0 := fun i =>
      contDiffAt_of_differentiableOn_slitDisk hr0 hrR (Yk_differentiableOn hr_lo hr_hi hQ i)
    have hsq_t : ∀ m, taylorPS (fun x => sqCoeff (fun i => Yk r i x) m) =
        sqCoeff (fun i => taylorPS (Yk r i)) m := by
      intro m
      unfold sqCoeff
      rw [taylorPS_sum _ _ (fun i _ => (hYk_cd i).mul (hYk_cd (m - i)))]
      exact Finset.sum_congr rfl fun i _ => taylorPS_mul (hYk_cd i) (hYk_cd (m - i))
    have hcu_t : ∀ m, taylorPS (fun x => cuCoeff (fun i => Yk r i x) m) =
        cuCoeff (fun i => taylorPS (Yk r i)) m := by
      intro m
      unfold cuCoeff
      have hsq_cd : ∀ j, ContDiffAt ℂ ⊤ (fun x => sqCoeff (fun i => Yk r i x) j) 0 := fun j =>
        ContDiffAt.sum fun i _ => (hYk_cd i).mul (hYk_cd (j - i))
      rw [taylorPS_sum _ _ (fun i _ => (hYk_cd i).mul (hsq_cd (m - i)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [taylorPS_mul (hYk_cd i) (hsq_cd (m - i)), hsq_t]
    have hcol_X2 : ∀ F k, col (PowerSeries.X ^ 2 * F) k = PowerSeries.X ^ 2 * col F k := by
      intro F k; rw [sq, mul_assoc, hcol_X_mul, hcol_X_mul, ← mul_assoc, ← sq]
    have hcol_X3 : ∀ F k, col (PowerSeries.X ^ 3 * F) k = PowerSeries.X ^ 3 * col F k := by
      intro F k; rw [pow_succ', mul_assoc, hcol_X_mul, hcol_X2, ← mul_assoc, ← pow_succ']
    have hcol_one : col (1 : PowerSeries (PowerSeries ℂ)) k = if k = 0 then 1 else 0 := by
      ext n
      cases n with
      | zero =>
        cases k with
        | zero => simp [col]
        | succ k => simp [col]
      | succ n =>
        split_ifs <;> simp [col]
    -- Rewrite LHS in terms of `vC * (X^3 * Z^3)`, etc.
    have hrew : vC * PowerSeries.X ^ 3 * Z ^ 3 -
        (PowerSeries.X + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Z ^ 2 +
        (1 + vC * (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) * Z - 1 =
        vC * (PowerSeries.X ^ 3 * Z ^ 3) - PowerSeries.X * Z ^ 2 -
        vC * (PowerSeries.X ^ 2 * Z ^ 2 + PowerSeries.X ^ 3 * Z ^ 2) +
        Z + vC * (PowerSeries.X ^ 2 * Z + PowerSeries.X ^ 3 * Z) - 1 := by ring
    rw [hrew]
    simp only [hcol_sub, hcol_add, hcol_vC_mul, hcol_X_mul, hcol_X2, hcol_X3, hcol_cuZ,
      hcol_sqZ, hcol_Z, hcol_one]
    -- Now match with `taylorPS` of `Yk_alg_eq`!
    have h0_nhds : (0 : ℂ) ∈ slitDisk r :=
      ball_r_subset_slitDisk hr0 hrR (Metric.mem_ball_self hr0)
    have hev : (fun x =>
        (-x ^ 3 * cuCoeff (fun i => Yk r i x) k +
          (-x + x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) k +
          (1 - x ^ 2 - x ^ 3) * Yk r k x - (if k = 0 then (1 : ℂ) else 0)) +
        (if k = 0 then (0 : ℂ) else
          x ^ 3 * cuCoeff (fun i => Yk r i x) (k - 1) -
          (x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) (k - 1) +
          (x ^ 2 + x ^ 3) * Yk r (k - 1) x)) =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isOpen_slitDisk r).mem_nhds h0_nhds] with x hx
      exact Yk_alg_eq hr_lo hr_hi hQ k hx
    have ht0 := taylorPS_congr hev
    rw [taylorPS_zero] at ht0
    have hcd_id : ContDiffAt ℂ ⊤ (id : ℂ → ℂ) 0 := contDiffAt_id
    have hcd_x2 : ContDiffAt ℂ ⊤ (fun x : ℂ => x ^ 2) 0 := hcd_id.pow 2
    have hcd_x3 : ContDiffAt ℂ ⊤ (fun x : ℂ => x ^ 3) 0 := hcd_id.pow 3
    have htx2 : taylorPS (fun x : ℂ => x ^ 2) = PowerSeries.X ^ 2 := by
      rw [sq, ← taylorPS_id]
      simpa [sq] using taylorPS_mul hcd_id hcd_id
    have htx3 : taylorPS (fun x : ℂ => x ^ 3) = PowerSeries.X ^ 3 := by
      rw [pow_succ', ← htx2, ← taylorPS_id]
      simpa [pow_succ'] using taylorPS_mul hcd_id hcd_x2
    have hsq_cd : ∀ j, ContDiffAt ℂ ⊤ (fun x => sqCoeff (fun i => Yk r i x) j) 0 := fun j =>
      ContDiffAt.sum fun i _ => (hYk_cd i).mul (hYk_cd (j - i))
    have hcu_cd : ∀ j, ContDiffAt ℂ ⊤ (fun x => cuCoeff (fun i => Yk r i x) j) 0 := fun j =>
      ContDiffAt.sum fun i _ => (hYk_cd i).mul (hsq_cd (j - i))
    -- Expand `taylorPS` of the LHS of `ht0`
    have h1 : taylorPS (fun x =>
        (-x ^ 3 * cuCoeff (fun i => Yk r i x) k +
          (-x + x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) k +
          (1 - x ^ 2 - x ^ 3) * Yk r k x - (if k = 0 then (1 : ℂ) else 0)) +
        (if k = 0 then (0 : ℂ) else
          x ^ 3 * cuCoeff (fun i => Yk r i x) (k - 1) -
          (x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) (k - 1) +
          (x ^ 2 + x ^ 3) * Yk r (k - 1) x)) =
        (-PowerSeries.X ^ 3 * cuCoeff (fun i => taylorPS (Yk r i)) k +
          (-PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
            sqCoeff (fun i => taylorPS (Yk r i)) k +
          (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * taylorPS (Yk r k) -
          (if k = 0 then (1 : PowerSeries ℂ) else 0)) +
        (if k = 0 then (0 : PowerSeries ℂ) else
          PowerSeries.X ^ 3 * cuCoeff (fun i => taylorPS (Yk r i)) (k - 1) -
          (PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
            sqCoeff (fun i => taylorPS (Yk r i)) (k - 1) +
          (PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * taylorPS (Yk r (k - 1))) := by
      have hcdA : ContDiffAt ℂ ⊤ (fun x : ℂ => -x ^ 3) 0 := hcd_x3.neg
      have hcdB : ContDiffAt ℂ ⊤ (fun x : ℂ => -x + x ^ 2 + x ^ 3) 0 :=
        (hcd_id.neg.add hcd_x2).add hcd_x3
      have hcdC : ContDiffAt ℂ ⊤ (fun x : ℂ => 1 - x ^ 2 - x ^ 3) 0 :=
        (contDiffAt_const.sub hcd_x2).sub hcd_x3
      have hcdD : ContDiffAt ℂ ⊤ (fun x : ℂ => x ^ 2 + x ^ 3) 0 := hcd_x2.add hcd_x3
      have hA : taylorPS (fun x : ℂ => -x ^ 3) = -PowerSeries.X ^ 3 := by
        rw [taylorPS_neg, htx3]
      have hB : taylorPS (fun x : ℂ => -x + x ^ 2 + x ^ 3) =
          -PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
        change taylorPS (fun x : ℂ => (-id x + x ^ 2) + x ^ 3) = _
        rw [taylorPS_add (hcd_id.neg.add hcd_x2) hcd_x3, taylorPS_add hcd_id.neg hcd_x2,
          taylorPS_neg, taylorPS_id, htx2, htx3]
      have hC : taylorPS (fun x : ℂ => 1 - x ^ 2 - x ^ 3) =
          1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
        rw [taylorPS_sub (contDiffAt_const.sub hcd_x2) hcd_x3,
          taylorPS_sub contDiffAt_const hcd_x2, taylorPS_const, map_one, htx2, htx3]
      have hD : taylorPS (fun x : ℂ => x ^ 2 + x ^ 3) = PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
        rw [taylorPS_add hcd_x2 hcd_x3, htx2, htx3]
      have hcd_part1 : ContDiffAt ℂ ⊤ (fun x =>
          -x ^ 3 * cuCoeff (fun i => Yk r i x) k +
            (-x + x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) k +
            (1 - x ^ 2 - x ^ 3) * Yk r k x - (if k = 0 then (1 : ℂ) else 0)) 0 :=
        (((hcdA.mul (hcu_cd k)).add (hcdB.mul (hsq_cd k))).add (hcdC.mul (hYk_cd k))).sub
          contDiffAt_const
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, add_zero]
        rw [taylorPS_sub (((hcdA.mul (hcu_cd 0)).add (hcdB.mul (hsq_cd 0))).add (hcdC.mul (hYk_cd 0)))
            contDiffAt_const,
          taylorPS_add ((hcdA.mul (hcu_cd 0)).add (hcdB.mul (hsq_cd 0))) (hcdC.mul (hYk_cd 0)),
          taylorPS_add (hcdA.mul (hcu_cd 0)) (hcdB.mul (hsq_cd 0)),
          taylorPS_mul hcdA (hcu_cd 0), taylorPS_mul hcdB (hsq_cd 0), taylorPS_mul hcdC (hYk_cd 0),
          hA, hB, hC, hcu_t, hsq_t, taylorPS_const, map_one]
      · simp only [hk, ↓reduceIte, sub_zero]
        have hcd_part2 : ContDiffAt ℂ ⊤ (fun x =>
            x ^ 3 * cuCoeff (fun i => Yk r i x) (k - 1) -
            (x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) (k - 1) +
            (x ^ 2 + x ^ 3) * Yk r (k - 1) x) 0 :=
          ((hcd_x3.mul (hcu_cd (k - 1))).sub (hcdD.mul (hsq_cd (k - 1)))).add
            (hcdD.mul (hYk_cd (k - 1)))
        rw [taylorPS_add (((hcdA.mul (hcu_cd k)).add (hcdB.mul (hsq_cd k))).add (hcdC.mul (hYk_cd k)))
            hcd_part2,
          taylorPS_add ((hcdA.mul (hcu_cd k)).add (hcdB.mul (hsq_cd k))) (hcdC.mul (hYk_cd k)),
          taylorPS_add (hcdA.mul (hcu_cd k)) (hcdB.mul (hsq_cd k)),
          taylorPS_add ((hcd_x3.mul (hcu_cd (k - 1))).sub (hcdD.mul (hsq_cd (k - 1))))
            (hcdD.mul (hYk_cd (k - 1))),
          taylorPS_sub (hcd_x3.mul (hcu_cd (k - 1))) (hcdD.mul (hsq_cd (k - 1))),
          taylorPS_mul hcdA (hcu_cd k), taylorPS_mul hcdB (hsq_cd k), taylorPS_mul hcdC (hYk_cd k),
          taylorPS_mul hcd_x3 (hcu_cd (k - 1)), taylorPS_mul hcdD (hsq_cd (k - 1)),
          taylorPS_mul hcdD (hYk_cd (k - 1)),
          hA, hB, hC, hD, htx3, hcu_t k, hsq_t k, hcu_t (k - 1), hsq_t (k - 1)]
    rw [h1] at ht0
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte] at ht0 ⊢; linear_combination ht0
    · simp only [hk, ↓reduceIte] at ht0 ⊢; linear_combination ht0
  have heq : YC = Z := OMA.R_oeis_a243366_R1.cubic_unique vC YC Z hYC hZ
  intro n k
  have hnk := congrArg (fun F => PowerSeries.coeff k (PowerSeries.coeff n F)) heq
  simpa [YC, Φ, φ, Z, taylorPS_coeff] using hnk

/-! ## Section 3b: Local Puiseux expansion near `x = r` and Catalan leading constants -/

private noncomputable abbrev ρ0 : ℝ := 1 / 200
private noncomputable abbrev ρ1 : ℝ := 1 / 150

private lemma ball_r_subset_ball_R0 {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000) :
    Metric.ball (r : ℂ) ρ1 ⊆ Metric.ball (0 : ℂ) R0 := by
  intro x hx
  have hxr : ‖x - (r : ℂ)‖ < ρ1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hr0 : 0 < r := by linarith
  have hrnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have htri : ‖x‖ ≤ ‖x - (r : ℂ)‖ + ‖(r : ℂ)‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - (r : ℂ)) (r : ℂ)
  rw [hrnorm] at htri
  simp only [Metric.mem_ball, dist_zero_right]
  change ‖x - (r : ℂ)‖ < 1 / 150 at hxr
  change ‖x‖ < 265 / 1000
  linarith

private lemma ball_r_norm_ge {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) {x : ℂ}
    (hx : x ∈ Metric.ball (r : ℂ) ρ1) : (25 / 100 : ℝ) ≤ ‖x‖ := by
  have hxr : ‖x - (r : ℂ)‖ < ρ1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hr0 : 0 < r := by linarith
  have hrnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hrev := norm_sub_norm_le (r : ℂ) x
  rw [norm_sub_rev, hrnorm] at hrev
  change ‖x - (r : ℂ)‖ < 1 / 150 at hxr
  linarith

private lemma ball_r_ne_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) {x : ℂ}
    (hx : x ∈ Metric.ball (r : ℂ) ρ1) : x ≠ 0 := by
  intro h0
  have := ball_r_norm_ge hr_lo hx
  rw [h0, norm_zero] at this
  norm_num at this

private noncomputable def f0Fun (_ : ℝ) (x : ℂ) : ℂ := -p1Fun x / (2 * p0Fun x)
private noncomputable def g0Fun (r : ℝ) (x : ℂ) : ℂ := -sqrtPhi r x / (2 * p0Fun x)
private noncomputable def a0Fun (r : ℝ) (x : ℂ) : ℂ := (1 - w3Fun x * f0Fun r x) * sqrtPhi r x
private noncomputable def b0Fun (r : ℝ) (x : ℂ) : ℂ := (-w3Fun x * g0Fun r x) * sqrtPhi r x
private noncomputable def den0Fun (r : ℝ) (x : ℂ) : ℂ :=
  a0Fun r x ^ 2 - b0Fun r x ^ 2 * (1 - x / (r : ℂ))

private lemma p0Fun_ne_zero_on_ball_r {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    {x : ℂ} (hx : x ∈ Metric.ball (r : ℂ) ρ1) : p0Fun x ≠ 0 := by
  have hxR : ‖x‖ ≤ R0 := le_of_lt (by
    simpa [Metric.mem_ball, dist_zero_right] using ball_r_subset_ball_R0 hr_lo hr_hi hx)
  exact div_ne_zero (ball_r_ne_zero hr_lo hx) (one_sub_vFun_ne_zero hxR)

private lemma den0Fun_eq {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ Metric.ball (r : ℂ) ρ1) :
    den0Fun r x = (w3Fun x ^ 2 + p1Fun x * w3Fun x + p0Fun x) / p0Fun x * Phi r x := by
  have hxR : ‖x‖ ≤ R0 := le_of_lt (by
    simpa [Metric.mem_ball, dist_zero_right] using ball_r_subset_ball_R0 hr_lo hr_hi hx)
  have hp0 : p0Fun x ≠ 0 := p0Fun_ne_zero_on_ball_r hr_lo hr_hi hx
  have hsq : sqrtPhi r x ^ 2 = Phi r x := sqrtPhi_sq hr_lo hr_hi hQ hxR
  have hPhi : Phi r x * (1 - x / (r : ℂ)) = delta2Fun x := Phi_mul_one_sub hr_lo hr_hi hQ x
  unfold den0Fun a0Fun b0Fun f0Fun g0Fun
  have h1 : ((1 - w3Fun x * (-p1Fun x / (2 * p0Fun x))) * sqrtPhi r x) ^ 2 -
      (-w3Fun x * (-sqrtPhi r x / (2 * p0Fun x)) * sqrtPhi r x) ^ 2 * (1 - x / (r : ℂ)) =
      (1 + w3Fun x * p1Fun x / p0Fun x + w3Fun x ^ 2 * (p1Fun x ^ 2 -
        sqrtPhi r x ^ 2 * (1 - x / (r : ℂ))) / (4 * p0Fun x ^ 2)) * sqrtPhi r x ^ 2 := by
    field_simp [hp0]; ring
  rw [h1, hsq, hPhi]
  unfold delta2Fun
  field_simp [hp0]; ring

private lemma den0Fun_ne_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    {x : ℂ} (hx : x ∈ Metric.ball (r : ℂ) ρ1) : den0Fun r x ≠ 0 := by
  rw [den0Fun_eq hr_lo hr_hi hQ hx]
  have hxR : ‖x‖ ≤ R0 := le_of_lt (by
    simpa [Metric.mem_ball, dist_zero_right] using ball_r_subset_ball_R0 hr_lo hr_hi hx)
  have hp0 : p0Fun x ≠ 0 := p0Fun_ne_zero_on_ball_r hr_lo hr_hi hx
  have hPhi_ne : Phi r x ≠ 0 := Complex.slitPlane_ne_zero (Phi_mem_slitPlane hr_lo hr_hi hQ hxR)
  refine mul_ne_zero (div_ne_zero ?_ hp0) hPhi_ne
  intro h0
  have hv := norm_vFun_le hxR
  have hu : ‖uFun x‖ ≤ 1 + Mv := by
    calc ‖-1 + vFun x‖ ≤ ‖(-1 : ℂ)‖ + ‖vFun x‖ := norm_add_le _ _
      _ ≤ 1 + Mv := by simp; linarith
  have hw3 : ‖w3Fun x‖ ≤ R0 ^ 2 * (1 + Mv) := by rw [w3Fun, norm_mul, norm_pow]; gcongr
  have hp1 : ‖p1Fun x‖ ≤ 1 + R0 ^ 3 + R0 ^ 2 * Mv := by
    unfold p1Fun
    calc ‖-1 + x ^ 3 + x ^ 2 * vFun x‖
        ≤ ‖-1 + x ^ 3‖ + ‖x ^ 2 * vFun x‖ := norm_add_le _ _
      _ ≤ ‖(-1 : ℂ)‖ + ‖x ^ 3‖ + ‖x ^ 2 * vFun x‖ := by linarith [norm_add_le (-1 : ℂ) (x ^ 3)]
      _ = 1 + ‖x‖ ^ 3 + ‖x‖ ^ 2 * ‖vFun x‖ := by simp [norm_pow]
      _ ≤ 1 + R0 ^ 3 + R0 ^ 2 * Mv := by gcongr
  have hden : ‖1 - vFun x‖ ≤ 1 + Mv := by
    calc ‖1 - vFun x‖ ≤ ‖(1 : ℂ)‖ + ‖vFun x‖ := norm_sub_le _ _
      _ ≤ 1 + Mv := by simp; linarith
  have hx_ge : (25 / 100 : ℝ) ≤ ‖x‖ := ball_r_norm_ge hr_lo hx
  have hp0_ge : (25 / 100 : ℝ) / (1 + Mv) ≤ ‖p0Fun x‖ := by
    rw [p0Fun, norm_div]
    have hpos : 0 < ‖1 - vFun x‖ := norm_pos_iff.mpr (one_sub_vFun_ne_zero hxR)
    exact (div_le_div_of_nonneg_right hx_ge (by norm_num [Mv])).trans
      (div_le_div_of_nonneg_left (norm_nonneg x) hpos hden)
  have htri : ‖p0Fun x‖ ≤ ‖w3Fun x‖ ^ 2 + ‖p1Fun x‖ * ‖w3Fun x‖ := by
    have : p0Fun x = -(w3Fun x ^ 2 + p1Fun x * w3Fun x) := by linear_combination h0
    rw [this, norm_neg]
    calc ‖w3Fun x ^ 2 + p1Fun x * w3Fun x‖
        ≤ ‖w3Fun x ^ 2‖ + ‖p1Fun x * w3Fun x‖ := norm_add_le _ _
      _ = ‖w3Fun x‖ ^ 2 + ‖p1Fun x‖ * ‖w3Fun x‖ := by simp [norm_pow]
  have hbig : (R0 ^ 2 * (1 + Mv)) ^ 2 + (1 + R0 ^ 3 + R0 ^ 2 * Mv) * (R0 ^ 2 * (1 + Mv)) <
      (25 / 100 : ℝ) / (1 + Mv) := by norm_num [R0, Mv]
  have h1 : ‖w3Fun x‖ ^ 2 ≤ (R0 ^ 2 * (1 + Mv)) ^ 2 := by gcongr
  have h2 : ‖p1Fun x‖ * ‖w3Fun x‖ ≤ (1 + R0 ^ 3 + R0 ^ 2 * Mv) * (R0 ^ 2 * (1 + Mv)) := by gcongr
  have h12 : ‖w3Fun x‖ ^ 2 + ‖p1Fun x‖ * ‖w3Fun x‖ < (25 / 100 : ℝ) / (1 + Mv) :=
    (add_le_add h1 h2).trans_lt hbig
  linarith

/-- Algebra on quadratic-extension pairs `(F, G)` representing `F + G * t` with `t^2 = s`. -/
private def pZero : ℂ × ℂ := (0, 0)
private def pAdd (a b : ℂ × ℂ) : ℂ × ℂ := (a.1 + b.1, a.2 + b.2)
private def pSub (a b : ℂ × ℂ) : ℂ × ℂ := (a.1 - b.1, a.2 - b.2)
private def pNeg (a : ℂ × ℂ) : ℂ × ℂ := (-a.1, -a.2)
private def pScale (c : ℂ) (a : ℂ × ℂ) : ℂ × ℂ := (c * a.1, c * a.2)
private def pMul (s : ℂ) (a b : ℂ × ℂ) : ℂ × ℂ :=
  (a.1 * b.1 + s * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def pMulT (s : ℂ) (a : ℂ × ℂ) : ℂ × ℂ := (s * a.2, a.1)
private def pMulTPow (s : ℂ) : ℕ → ℂ × ℂ → ℂ × ℂ
  | 0, a => a
  | m + 1, a => pMulT s (pMulTPow s m a)
private def pSum {ι : Type*} (S : Finset ι) (f : ι → ℂ × ℂ) : ℂ × ℂ :=
  (∑ i ∈ S, (f i).1, ∑ i ∈ S, (f i).2)
private def pEval (t : ℂ) (a : ℂ × ℂ) : ℂ := a.1 + a.2 * t

/-- Pole exponent `expT k`: `0` for `k = 0`, `2k - 1` for `k ≥ 1`. -/
private def expT : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * k + 1

private lemma pEval_add (t : ℂ) (a b : ℂ × ℂ) : pEval t (pAdd a b) = pEval t a + pEval t b := by
  simp [pEval, pAdd]; ring
private lemma pEval_sub (t : ℂ) (a b : ℂ × ℂ) : pEval t (pSub a b) = pEval t a - pEval t b := by
  simp [pEval, pSub]; ring
private lemma pEval_neg (t : ℂ) (a : ℂ × ℂ) : pEval t (pNeg a) = -pEval t a := by
  simp [pEval, pNeg]; ring
private lemma pEval_scale (t c : ℂ) (a : ℂ × ℂ) : pEval t (pScale c a) = c * pEval t a := by
  simp [pEval, pScale]; ring
private lemma pEval_mul {t s : ℂ} (hts : t ^ 2 = s) (a b : ℂ × ℂ) :
    pEval t (pMul s a b) = pEval t a * pEval t b := by
  simp only [pEval, pMul]; rw [← hts]; ring
private lemma pEval_mulT {t s : ℂ} (hts : t ^ 2 = s) (a : ℂ × ℂ) :
    pEval t (pMulT s a) = pEval t a * t := by
  simp only [pEval, pMulT]; rw [← hts]; ring
private lemma pEval_mulTPow {t s : ℂ} (hts : t ^ 2 = s) (m : ℕ) (a : ℂ × ℂ) :
    pEval t (pMulTPow s m a) = pEval t a * t ^ m := by
  induction m with
  | zero => simp; norm_num [pMulTPow]
  | succ m ih => rw [pMulTPow, pEval_mulT hts, ih, pow_succ]; ring
private lemma pEval_sum {ι : Type*} (t : ℂ) (S : Finset ι) (f : ι → ℂ × ℂ) :
    pEval t (pSum S f) = ∑ i ∈ S, pEval t (f i) := by
  simp [pEval, pSum, Finset.sum_mul, Finset.sum_add_distrib]

private lemma pMulTPow_zero_fst (m : ℕ) (hm : 1 ≤ m) (a : ℂ × ℂ) :
    (pMulTPow 0 m a).1 = 0 := by
  cases m with
  | zero => omega
  | succ m => simp [pMulTPow, pMulT]

/-- Square convolution in `(F, G)`-pairs scaled by `t^(expT_target)`. -/
private def pSqRem (s : ℂ) (P : ℕ → ℂ × ℂ) (m : ℕ) : ℂ × ℂ :=
  pSum (Finset.Ioo 0 m) (fun i => pMul s (P i) (P (m - i)))

/-- Square convolution `[u^j] Y^2` multiplied by `t^(expT j)`. -/
private def pSqScaled (s : ℂ) (P : ℕ → ℂ × ℂ) (j : ℕ) : ℂ × ℂ :=
  pSum (Finset.range (j + 1)) (fun i =>
    pMulTPow s (expT j - (expT i + expT (j - i))) (pMul s (P i) (P (j - i))))

/-- Cube convolution `[u^j] Y^3` multiplied by `t^(expT j)`. -/
private def pCuScaled (s : ℂ) (P : ℕ → ℂ × ℂ) (j : ℕ) : ℂ × ℂ :=
  pSum (Finset.range (j + 1)) (fun i =>
    pMulTPow s (expT j - (expT i + expT (j - i))) (pMul s (P i) (pSqScaled s P (j - i))))

/-- Cube remainder `cuRem` at `m = k + 1` multiplied by `t^(2*k)`. -/
private def pCuRemScaled (s : ℂ) (P : ℕ → ℂ × ℂ) (k : ℕ) : ℂ × ℂ :=
  pAdd
    (pMul s (P 0) (pSqRem s P (k + 1)))
    (pSum (Finset.Ioo 0 (k + 1)) (fun i => pMul s (P i) (pSqScaled s P (k + 1 - i))))

/-- Structurally recursive prefix of local Puiseux pairs `(F_i, G_i)` on `B(r, ρ₁)`. -/
private noncomputable def PGPrefix (r : ℝ) : ℕ → ℕ → ℂ → ℂ × ℂ
  | 0 => fun i x => if i = 0 then (f0Fun r x, g0Fun r x) else pZero
  | k + 1 =>
      let prev := PGPrefix r k
      fun i x =>
        if i ≤ k then prev i x
        else if i = k + 1 then
          let s : ℂ := 1 - x / (r : ℂ)
          let P : ℕ → ℂ × ℂ := fun j => prev j x
          let qTerm : ℂ × ℂ :=
            pAdd
              (pSub (pScale (x ^ 3) (pCuScaled s P k)) (pScale (x ^ 2 + x ^ 3) (pSqScaled s P k)))
              (pScale (x ^ 2 + x ^ 3) (P k))
          let numP : ℂ × ℂ :=
            pNeg (pAdd
              (pAdd
                (pScale (-x ^ 3) (pCuRemScaled s P k))
                (pScale (-x + x ^ 2 + x ^ 3) (pSqRem s P (k + 1))))
              (pMulTPow s (2 * k - expT k) qTerm))
          let invA : ℂ × ℂ := (a0Fun r x / den0Fun r x, -b0Fun r x / den0Fun r x)
          pMul s numP invA
        else pZero

/-- The `k`-th Puiseux pair `(F_k, G_k)` on `B(r, ρ₁)` so `t^(expT k) Y_k = F_k + G_k t`. -/
private noncomputable def PGPair (r : ℝ) (k : ℕ) (x : ℂ) : ℂ × ℂ := PGPrefix r k k x

private lemma PGPrefix_eq_PGPair (r : ℝ) {m i : ℕ} (hi : i ≤ m) (x : ℂ) :
    PGPrefix r m i x = PGPair r i x := by
  induction m with
  | zero =>
    have : i = 0 := Nat.le_zero.mp hi; subst this; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      show (if i ≤ m then PGPrefix r m i x else _) = PGPair r i x
      rw [if_pos him]; exact ih him
    · rfl

private lemma PGPair_zero (r : ℝ) (x : ℂ) : PGPair r 0 x = (f0Fun r x, g0Fun r x) := by
  simp [PGPair, PGPrefix]

private lemma PGPair_succ (r : ℝ) (k : ℕ) (x : ℂ) :
    let s : ℂ := 1 - x / (r : ℂ)
    let P : ℕ → ℂ × ℂ := fun j => PGPair r j x
    let qTerm : ℂ × ℂ :=
      pAdd
        (pSub (pScale (x ^ 3) (pCuScaled s P k)) (pScale (x ^ 2 + x ^ 3) (pSqScaled s P k)))
        (pScale (x ^ 2 + x ^ 3) (P k))
    let numP : ℂ × ℂ :=
      pNeg (pAdd
        (pAdd
          (pScale (-x ^ 3) (pCuRemScaled s P k))
          (pScale (-x + x ^ 2 + x ^ 3) (pSqRem s P (k + 1))))
        (pMulTPow s (2 * k - expT k) qTerm))
    let invA : ℂ × ℂ := (a0Fun r x / den0Fun r x, -b0Fun r x / den0Fun r x)
    PGPair r (k + 1) x = pMul s numP invA := by
  dsimp only
  have hle : ∀ j ≤ k, PGPrefix r k j x = PGPair r j x := fun j hj => PGPrefix_eq_PGPair r hj x
  have h0 : PGPair r (k + 1) x =
      let s : ℂ := 1 - x / (r : ℂ)
      let P : ℕ → ℂ × ℂ := fun j => PGPrefix r k j x
      let qTerm : ℂ × ℂ :=
        pAdd
          (pSub (pScale (x ^ 3) (pCuScaled s P k)) (pScale (x ^ 2 + x ^ 3) (pSqScaled s P k)))
          (pScale (x ^ 2 + x ^ 3) (P k))
      let numP : ℂ × ℂ :=
        pNeg (pAdd
          (pAdd
            (pScale (-x ^ 3) (pCuRemScaled s P k))
            (pScale (-x + x ^ 2 + x ^ 3) (pSqRem s P (k + 1))))
          (pMulTPow s (2 * k - expT k) qTerm))
      let invA : ℂ × ℂ := (a0Fun r x / den0Fun r x, -b0Fun r x / den0Fun r x)
      pMul s numP invA := by
    simp [PGPair, PGPrefix]
  rw [h0]
  have hsqRem : pSqRem (1 - x / (r : ℂ)) (fun j => PGPrefix r k j x) (k + 1) =
      pSqRem (1 - x / (r : ℂ)) (fun j => PGPair r j x) (k + 1) := by
    unfold pSqRem pSum; congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · dsimp only; have := Finset.mem_Ioo.mp hi; rw [hle i (by omega), hle (k + 1 - i) (by omega)]
    · dsimp only; have := Finset.mem_Ioo.mp hi; rw [hle i (by omega), hle (k + 1 - i) (by omega)]
  have hsqSc : ∀ m ≤ k, pSqScaled (1 - x / (r : ℂ)) (fun j => PGPrefix r k j x) m =
      pSqScaled (1 - x / (r : ℂ)) (fun j => PGPair r j x) m := by
    intro m hm; unfold pSqScaled pSum; congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · dsimp only; have := Finset.mem_range.mp hi; rw [hle i (by omega), hle (m - i) (by omega)]
    · dsimp only; have := Finset.mem_range.mp hi; rw [hle i (by omega), hle (m - i) (by omega)]
  have hcuSc : pCuScaled (1 - x / (r : ℂ)) (fun j => PGPrefix r k j x) k =
      pCuScaled (1 - x / (r : ℂ)) (fun j => PGPair r j x) k := by
    unfold pCuScaled pSum; congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · dsimp only; have := Finset.mem_range.mp hi; rw [hle i (by omega), hsqSc (k - i) (by omega)]
    · dsimp only; have := Finset.mem_range.mp hi; rw [hle i (by omega), hsqSc (k - i) (by omega)]
  have hcuRem : pCuRemScaled (1 - x / (r : ℂ)) (fun j => PGPrefix r k j x) k =
      pCuRemScaled (1 - x / (r : ℂ)) (fun j => PGPair r j x) k := by
    unfold pCuRemScaled
    dsimp only
    rw [hle 0 (Nat.zero_le k), hsqRem]
    congr 1; unfold pSum; congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · dsimp only; have := Finset.mem_Ioo.mp hi; rw [hle i (by omega), hsqSc (k + 1 - i) (by omega)]
    · dsimp only; have := Finset.mem_Ioo.mp hi; rw [hle i (by omega), hsqSc (k + 1 - i) (by omega)]
  dsimp only
  rw [hcuRem, hsqRem, hcuSc, hsqSc k le_rfl, hle k le_rfl]

private lemma expT_le_two_mul (j : ℕ) : expT j ≤ 2 * j := by
  cases j with | zero => simp [expT] | succ j => simp [expT]

private lemma expT_add_le_expT {i j : ℕ} (hij : i ≤ j) :
    expT i + expT (j - i) ≤ expT j := by
  cases i with
  | zero => simp; norm_num [expT]
  | succ i =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp [expT]
    · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - (i + 1) ≠ 0)
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [hb, hc]; simp [expT]; omega

private lemma expT_add_eq_two_mul {k i : ℕ} (hi1 : 0 < i) (hi2 : i < k + 1) :
    expT i + expT (k + 1 - i) = 2 * k := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + 1 - (a + 1) ≠ 0)
  rw [hb]; simp [expT]; omega

private lemma expT_add_lt_expT {i j : ℕ} (hi1 : 0 < i) (hi2 : i < j) :
    expT i + expT (j - i) < expT j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - (a + 1) ≠ 0)
  obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [hb, hc]; simp [expT]; omega

private lemma pEval_PGPair {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    ∀ k : ℕ, ∀ x ∈ Metric.ball (r : ℂ) ρ1 ∩ slitDisk r,
      pEval (tFun r x) (PGPair r k x) = tFun r x ^ expT k * Yk r k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx
    have hxb : x ∈ Metric.ball (r : ℂ) ρ1 := hx.1
    have hxs : x ∈ slitDisk r := hx.2
    have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hxs.2
    have hts : tFun r x ^ 2 = 1 - x / (r : ℂ) := tFun_sq h1m
    have ht0 : tFun r x ≠ 0 := tFun_ne_zero r x
    cases k with
    | zero =>
      rw [PGPair_zero, expT, pow_zero, one_mul, Yk_zero,
        Y0Fun_eq_near_r hr_lo hr_hi hQ hxs (ball_r_ne_zero hr_lo hxb)]
      simp only [pEval, f0Fun, g0Fun]; ring
    | succ k =>
      have ih_le : ∀ j ≤ k, pEval (tFun r x) (PGPair r j x) = tFun r x ^ expT j * Yk r j x :=
        fun j hj => ih j (Nat.lt_succ_of_le hj) x hx
      set s : ℂ := 1 - x / (r : ℂ)
      set t : ℂ := tFun r x
      set P : ℕ → ℂ × ℂ := fun j => PGPair r j x
      have hsqRem : pEval t (pSqRem s P (k + 1)) = t ^ (2 * k) * sqRem (fun i => Yk r i x) (k + 1) := by
        unfold pSqRem sqRem
        rw [pEval_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi1 : 0 < i := (Finset.mem_Ioo.mp hi).1
        have hi2 : i < k + 1 := (Finset.mem_Ioo.mp hi).2
        rw [pEval_mul hts, ih_le i (by omega), ih_le (k + 1 - i) (by omega)]
        rw [← expT_add_eq_two_mul hi1 hi2, pow_add]; ring
      have hsqSc : ∀ m ≤ k, pEval t (pSqScaled s P m) =
          t ^ expT m * sqCoeff (fun i => Yk r i x) m := by
        intro m hm
        unfold pSqScaled sqCoeff
        rw [pEval_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [pEval_mulTPow hts, pEval_mul hts, ih_le i (by omega), ih_le (m - i) (by omega)]
        have hle := expT_add_le_expT hi'
        have hpow : t ^ expT i * t ^ expT (m - i) * t ^ (expT m - (expT i + expT (m - i))) =
            t ^ expT m := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
        linear_combination (Yk r i x * Yk r (m - i) x) * hpow
      have hcuSc : pEval t (pCuScaled s P k) = t ^ expT k * cuCoeff (fun i => Yk r i x) k := by
        unfold pCuScaled cuCoeff
        rw [pEval_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [pEval_mulTPow hts, pEval_mul hts, ih_le i (by omega), hsqSc (k - i) (by omega)]
        have hle := expT_add_le_expT hi'
        have hpow : t ^ expT i * t ^ expT (k - i) * t ^ (expT k - (expT i + expT (k - i))) =
            t ^ expT k := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
        linear_combination (Yk r i x * sqCoeff (fun j => Yk r j x) (k - i)) * hpow
      have hcuRem : pEval t (pCuRemScaled s P k) = t ^ (2 * k) * cuRem (fun i => Yk r i x) (k + 1) := by
        unfold pCuRemScaled cuRem
        rw [pEval_add, pEval_mul hts, ih_le 0 (Nat.zero_le k), expT, pow_zero, one_mul, hsqRem,
          pEval_sum, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi1 : 0 < i := (Finset.mem_Ioo.mp hi).1
          have hi2 : i < k + 1 := (Finset.mem_Ioo.mp hi).2
          rw [pEval_mul hts, ih_le i (by omega), hsqSc (k + 1 - i) (by omega)]
          rw [← expT_add_eq_two_mul hi1 hi2, pow_add]; ring
      have hP0y_pair : P0y x (Y0Fun r x) = (a0Fun r x + b0Fun r x * t) * t := by
        rw [P0y_Y0Fun hr_lo hr_hi hQ hxs]
        have hy0 := ih_le 0 (Nat.zero_le k)
        rw [expT, pow_zero, one_mul, Yk_zero, PGPair_zero] at hy0
        unfold pEval at hy0
        unfold a0Fun b0Fun
        rw [← hy0]; ring
      have hden_ne : den0Fun r x ≠ 0 := den0Fun_ne_zero hr_lo hr_hi hQ hxb
      have hinvA : (a0Fun r x + b0Fun r x * t) *
          pEval t (a0Fun r x / den0Fun r x, -b0Fun r x / den0Fun r x) = 1 := by
        simp only [pEval, den0Fun]
        have h1 : (a0Fun r x + b0Fun r x * t) *
            (a0Fun r x / (a0Fun r x ^ 2 - b0Fun r x ^ 2 * s) +
              -b0Fun r x / (a0Fun r x ^ 2 - b0Fun r x ^ 2 * s) * t) =
            (a0Fun r x ^ 2 - b0Fun r x ^ 2 * t ^ 2) / (a0Fun r x ^ 2 - b0Fun r x ^ 2 * s) := by ring
        change (a0Fun r x + b0Fun r x * t) *
            (a0Fun r x / (a0Fun r x ^ 2 - b0Fun r x ^ 2 * s) +
              -b0Fun r x / (a0Fun r x ^ 2 - b0Fun r x ^ 2 * s) * t) = 1
        rw [h1, hts]
        exact div_self hden_ne
      have hab_ne : a0Fun r x + b0Fun r x * t ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hinvA; exact zero_ne_one hinvA
      have hrec := Yk_succ_eq hr_lo hr_hi hQ k hxs
      rw [PGPair_succ]
      dsimp only
      have hts0 : t ^ 2 = 1 - x / (r : ℂ) := hts
      simp only [pEval_mul hts0, pEval_neg, pEval_add, pEval_sub, pEval_scale, pEval_mulTPow hts0]
      dsimp only [s, P] at hcuRem hsqRem hcuSc hsqSc
      rw [hcuRem, hsqRem, hcuSc, hsqSc k le_rfl, ih_le k le_rfl]
      have hpow_k : t ^ expT k * t ^ (2 * k - expT k) = t ^ (2 * k) := by
        rw [← pow_add, Nat.add_sub_of_le (expT_le_two_mul k)]
      have hnum_eq :
          -(-x ^ 3 * (t ^ (2 * k) * cuRem (fun i => Yk r i x) (k + 1)) +
              (-x + x ^ 2 + x ^ 3) * (t ^ (2 * k) * sqRem (fun i => Yk r i x) (k + 1)) +
            (x ^ 3 * (t ^ expT k * cuCoeff (fun i => Yk r i x) k) -
                (x ^ 2 + x ^ 3) * (t ^ expT k * sqCoeff (fun i => Yk r i x) k) +
              (x ^ 2 + x ^ 3) * (t ^ expT k * Yk r k x)) * t ^ (2 * k - expT k)) =
          t ^ (2 * k) * (P0y x (Y0Fun r x) * Yk r (k + 1) x) := by
        have h1 :
            (x ^ 3 * (t ^ expT k * cuCoeff (fun i => Yk r i x) k) -
                (x ^ 2 + x ^ 3) * (t ^ expT k * sqCoeff (fun i => Yk r i x) k) +
              (x ^ 2 + x ^ 3) * (t ^ expT k * Yk r k x)) * t ^ (2 * k - expT k) =
            t ^ (2 * k) * (x ^ 3 * cuCoeff (fun i => Yk r i x) k -
                (x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) k +
                (x ^ 2 + x ^ 3) * Yk r k x) := by
          linear_combination (x ^ 3 * cuCoeff (fun i => Yk r i x) k -
              (x ^ 2 + x ^ 3) * sqCoeff (fun i => Yk r i x) k +
              (x ^ 2 + x ^ 3) * Yk r k x) * hpow_k
        rw [h1]
        linear_combination -t ^ (2 * k) * hrec
      rw [hnum_eq, hP0y_pair]
      have hmul : (t ^ (2 * k) * ((a0Fun r x + b0Fun r x * t) * t * Yk r (k + 1) x)) *
          pEval t (a0Fun r x / den0Fun r x, -b0Fun r x / den0Fun r x) =
          (t ^ (2 * k + 1) * Yk r (k + 1) x) *
          ((a0Fun r x + b0Fun r x * t) *
            pEval t (a0Fun r x / den0Fun r x, -b0Fun r x / den0Fun r x)) := by
        rw [pow_succ]; ring
      rw [hmul, hinvA, mul_one]
      rfl

private lemma PGPair_differentiableOn {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    ∀ k : ℕ, DifferentiableOn ℂ (fun x => (PGPair r k x).1) (Metric.ball (r : ℂ) ρ1) ∧
      DifferentiableOn ℂ (fun x => (PGPair r k x).2) (Metric.ball (r : ℂ) ρ1) := by
  have hsub := ball_r_subset_ball_R0 hr_lo hr_hi
  have hv := vFun_differentiableOn.mono hsub
  have hp1 : DifferentiableOn ℂ p1Fun (Metric.ball (r : ℂ) ρ1) := by
    intro x hx; have := hv x hx; unfold p1Fun; fun_prop (disch := assumption)
  have hp0 : DifferentiableOn ℂ p0Fun (Metric.ball (r : ℂ) ρ1) := by
    intro x hx
    have hxR : ‖x‖ ≤ R0 := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hsub hx)
    have h1 : DifferentiableWithinAt ℂ (fun z => 1 - vFun z) (Metric.ball (r : ℂ) ρ1) x := by
      have := hv x hx; fun_prop (disch := assumption)
    exact differentiableWithinAt_id.div h1 (one_sub_vFun_ne_zero hxR)
  have hw3 : DifferentiableOn ℂ w3Fun (Metric.ball (r : ℂ) ρ1) := by
    intro x hx; have := hv x hx; unfold w3Fun uFun; fun_prop (disch := assumption)
  have hsp := (sqrtPhi_differentiableOn hr_lo hr_hi hQ).mono hsub
  have hf0 : DifferentiableOn ℂ (f0Fun r) (Metric.ball (r : ℂ) ρ1) := by
    intro x hx
    have h1 := hp1 x hx
    have h2 := hp0 x hx
    have hne : 2 * p0Fun x ≠ 0 := mul_ne_zero two_ne_zero (p0Fun_ne_zero_on_ball_r hr_lo hr_hi hx)
    exact h1.neg.div (h2.const_mul 2) hne
  have hg0 : DifferentiableOn ℂ (g0Fun r) (Metric.ball (r : ℂ) ρ1) := by
    intro x hx
    have h1 := hsp x hx
    have h2 := hp0 x hx
    have hne : 2 * p0Fun x ≠ 0 := mul_ne_zero two_ne_zero (p0Fun_ne_zero_on_ball_r hr_lo hr_hi hx)
    exact h1.neg.div (h2.const_mul 2) hne
  have ha0 : DifferentiableOn ℂ (a0Fun r) (Metric.ball (r : ℂ) ρ1) := by
    intro x hx
    have h1 := hw3 x hx; have h2 := hf0 x hx; have h3 := hsp x hx
    unfold a0Fun; fun_prop (disch := assumption)
  have hb0 : DifferentiableOn ℂ (b0Fun r) (Metric.ball (r : ℂ) ρ1) := by
    intro x hx
    have h1 := hw3 x hx; have h2 := hg0 x hx; have h3 := hsp x hx
    unfold b0Fun; fun_prop (disch := assumption)
  have hden0 : DifferentiableOn ℂ (den0Fun r) (Metric.ball (r : ℂ) ρ1) := by
    intro x hx
    have h1 := ha0 x hx; have h2 := hb0 x hx
    unfold den0Fun; fun_prop (disch := assumption)
  have hinvA1 : DifferentiableOn ℂ (fun x => a0Fun r x / den0Fun r x) (Metric.ball (r : ℂ) ρ1) :=
    fun x hx => (ha0 x hx).div (hden0 x hx) (den0Fun_ne_zero hr_lo hr_hi hQ hx)
  have hinvA2 : DifferentiableOn ℂ (fun x => -b0Fun r x / den0Fun r x) (Metric.ball (r : ℂ) ρ1) :=
    fun x hx => (hb0 x hx).neg.div (hden0 x hx) (den0Fun_ne_zero hr_lo hr_hi hQ hx)
  -- Closure lemmas for pair operations
  have hS : DifferentiableOn ℂ (fun x => 1 - x / (r : ℂ)) (Metric.ball (r : ℂ) ρ1) := by
    intro x _; fun_prop
  have hpAdd : ∀ {f g : ℂ → ℂ × ℂ},
      (DifferentiableOn ℂ (fun x => (f x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (f x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (g x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (g x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (pAdd (f x) (g x)).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (pAdd (f x) (g x)).2) (Metric.ball (r : ℂ) ρ1)) :=
    fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  have hpSub : ∀ {f g : ℂ → ℂ × ℂ},
      (DifferentiableOn ℂ (fun x => (f x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (f x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (g x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (g x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (pSub (f x) (g x)).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (pSub (f x) (g x)).2) (Metric.ball (r : ℂ) ρ1)) :=
    fun hf hg => ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩
  have hpNeg : ∀ {f : ℂ → ℂ × ℂ},
      (DifferentiableOn ℂ (fun x => (f x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (f x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (pNeg (f x)).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (pNeg (f x)).2) (Metric.ball (r : ℂ) ρ1)) :=
    fun hf => ⟨hf.1.neg, hf.2.neg⟩
  have hpScale : ∀ {c : ℂ → ℂ} {f : ℂ → ℂ × ℂ},
      DifferentiableOn ℂ c (Metric.ball (r : ℂ) ρ1) →
      (DifferentiableOn ℂ (fun x => (f x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (f x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (pScale (c x) (f x)).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (pScale (c x) (f x)).2) (Metric.ball (r : ℂ) ρ1)) :=
    fun hc hf => ⟨hc.mul hf.1, hc.mul hf.2⟩
  have hpMul : ∀ {f g : ℂ → ℂ × ℂ},
      (DifferentiableOn ℂ (fun x => (f x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (f x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (g x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (g x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (pMul (1 - x / (r : ℂ)) (f x) (g x)).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (pMul (1 - x / (r : ℂ)) (f x) (g x)).2) (Metric.ball (r : ℂ) ρ1)) :=
    fun hf hg => ⟨(hf.1.mul hg.1).add ((hS.mul hf.2).mul hg.2), (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩
  have hpMulTPow : ∀ (m : ℕ) {f : ℂ → ℂ × ℂ},
      (DifferentiableOn ℂ (fun x => (f x).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (f x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (pMulTPow (1 - x / (r : ℂ)) m (f x)).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (pMulTPow (1 - x / (r : ℂ)) m (f x)).2) (Metric.ball (r : ℂ) ρ1)) := by
    intro m f hf
    induction m with
    | zero => exact hf
    | succ m ih => exact ⟨hS.mul ih.2, ih.1⟩
  have hpSum : ∀ {S : Finset ℕ} {f : ℕ → ℂ → ℂ × ℂ},
      (∀ i ∈ S, DifferentiableOn ℂ (fun x => (f i x).1) (Metric.ball (r : ℂ) ρ1) ∧
                DifferentiableOn ℂ (fun x => (f i x).2) (Metric.ball (r : ℂ) ρ1)) →
      (DifferentiableOn ℂ (fun x => (pSum S (fun i => f i x)).1) (Metric.ball (r : ℂ) ρ1) ∧
       DifferentiableOn ℂ (fun x => (pSum S (fun i => f i x)).2) (Metric.ball (r : ℂ) ρ1)) :=
    fun h => ⟨DifferentiableOn.fun_sum fun i hi => (h i hi).1,
              DifferentiableOn.fun_sum fun i hi => (h i hi).2⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have h1 : (fun x => (PGPair r 0 x).1) = f0Fun r := funext fun x => by simp [PGPair_zero]
      have h2 : (fun x => (PGPair r 0 x).2) = g0Fun r := funext fun x => by simp [PGPair_zero]
      rw [h1, h2]; exact ⟨hf0, hg0⟩
    | succ k =>
      have ih_le : ∀ j ≤ k, DifferentiableOn ℂ (fun x => (PGPair r j x).1) (Metric.ball (r : ℂ) ρ1) ∧
          DifferentiableOn ℂ (fun x => (PGPair r j x).2) (Metric.ball (r : ℂ) ρ1) :=
        fun j hj => ih j (Nat.lt_succ_of_le hj)
      have hsqRem := hpSum (S := Finset.Ioo 0 (k + 1)) (f := fun i x =>
        pMul (1 - x / (r : ℂ)) (PGPair r i x) (PGPair r (k + 1 - i) x)) fun i hi => by
        have := Finset.mem_Ioo.mp hi
        exact hpMul (ih_le i (by omega)) (ih_le (k + 1 - i) (by omega))
      have hsqSc : ∀ m ≤ k, DifferentiableOn ℂ
          (fun x => (pSqScaled (1 - x / (r : ℂ)) (fun j => PGPair r j x) m).1) (Metric.ball (r : ℂ) ρ1) ∧
          DifferentiableOn ℂ
          (fun x => (pSqScaled (1 - x / (r : ℂ)) (fun j => PGPair r j x) m).2) (Metric.ball (r : ℂ) ρ1) := by
        intro m hm
        exact hpSum fun i hi => by
          have := Finset.mem_range.mp hi
          exact hpMulTPow _ (hpMul (ih_le i (by omega)) (ih_le (m - i) (by omega)))
      have hcuSc := hpSum (S := Finset.range (k + 1)) (f := fun i x =>
        pMulTPow (1 - x / (r : ℂ)) (expT k - (expT i + expT (k - i)))
          (pMul (1 - x / (r : ℂ)) (PGPair r i x)
            (pSqScaled (1 - x / (r : ℂ)) (fun j => PGPair r j x) (k - i)))) fun i hi => by
        have := Finset.mem_range.mp hi
        exact hpMulTPow _ (hpMul (ih_le i (by omega)) (hsqSc (k - i) (by omega)))
      have hcuRem := hpAdd (hpMul (ih_le 0 (Nat.zero_le k)) hsqRem)
        (hpSum (S := Finset.Ioo 0 (k + 1)) (f := fun i x =>
          pMul (1 - x / (r : ℂ)) (PGPair r i x)
            (pSqScaled (1 - x / (r : ℂ)) (fun j => PGPair r j x) (k + 1 - i))) fun i hi => by
          have := Finset.mem_Ioo.mp hi
          exact hpMul (ih_le i (by omega)) (hsqSc (k + 1 - i) (by omega)))
      have hpoly1 : DifferentiableOn ℂ (fun x : ℂ => -x ^ 3) (Metric.ball (r : ℂ) ρ1) := by
        intro x _; fun_prop
      have hpoly2 : DifferentiableOn ℂ (fun x : ℂ => -x + x ^ 2 + x ^ 3) (Metric.ball (r : ℂ) ρ1) := by
        intro x _; fun_prop
      have hpoly3 : DifferentiableOn ℂ (fun x : ℂ => x ^ 3) (Metric.ball (r : ℂ) ρ1) := by
        intro x _; fun_prop
      have hpoly4 : DifferentiableOn ℂ (fun x : ℂ => x ^ 2 + x ^ 3) (Metric.ball (r : ℂ) ρ1) := by
        intro x _; fun_prop
      have hqTerm := hpAdd (hpSub (hpScale hpoly3 hcuSc) (hpScale hpoly4 (hsqSc k le_rfl)))
        (hpScale hpoly4 (ih_le k le_rfl))
      have hnumP := hpNeg (hpAdd (hpAdd (hpScale hpoly1 hcuRem) (hpScale hpoly2 hsqRem))
        (hpMulTPow (2 * k - expT k) hqTerm))
      have hres := hpMul (g := fun x => (a0Fun r x / den0Fun r x, -b0Fun r x / den0Fun r x))
        hnumP ⟨hinvA1, hinvA2⟩
      have h1 : (fun x => (PGPair r (k + 1) x).1) = _ :=
        funext fun x => congrArg Prod.fst (PGPair_succ r k x)
      have h2 : (fun x => (PGPair r (k + 1) x).2) = _ :=
        funext fun x => congrArg Prod.snd (PGPair_succ r k x)
      rw [h1, h2]
      exact hres

/-- Real constants `τ`, `B`, and `β` evaluated at `x = r`. -/
private noncomputable def tauReal (r : ℝ) : ℝ := -(p1Fun (r : ℂ)).re / (2 * (p0Fun (r : ℂ)).re)
private noncomputable def BReal (r : ℝ) : ℝ := Real.sqrt (Phi r (r : ℂ)).re / (2 * (p0Fun (r : ℂ)).re)
private noncomputable def P0yyReal (r : ℝ) : ℝ :=
  -6 * r ^ 3 * tauReal r + 2 * (-r + r ^ 2 + r ^ 3)
private noncomputable def Q0Real (r : ℝ) : ℝ :=
  r ^ 3 * tauReal r ^ 3 - (r ^ 2 + r ^ 3) * tauReal r ^ 2 + (r ^ 2 + r ^ 3) * tauReal r
private noncomputable def betaReal (r : ℝ) : ℝ :=
  2 * Q0Real r / (P0yyReal r * BReal r ^ 2)

private lemma Phi_r_im_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    (Phi r (r : ℂ)).im = 0 := by
  have hr0 : 0 < r := by linarith
  have hrR : r < R0 := by norm_num [R0]; linarith
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R0 := by
    simp [Metric.mem_ball, dist_zero_right, Complex.norm_real, abs_of_pos hr0, hrR]
  have hcont : ContinuousAt (fun t : ℝ => (Phi r (t : ℂ)).im) r := by
    have h1 := ((Phi_differentiableOn hr_lo hr_hi hQ).continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds hr_mem)).comp Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_im.continuousAt.comp h1
  have hseq : Tendsto (fun n : ℕ => r - 1 / ((n : ℝ) + 1000)) atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1000)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hlim : Tendsto (fun n : ℕ => (Phi r ((r - 1 / ((n : ℝ) + 1000) : ℝ) : ℂ)).im) atTop
      (𝓝 (Phi r (r : ℂ)).im) := hcont.tendsto.comp hseq
  have hzero : ∀ n : ℕ, (Phi r ((r - 1 / ((n : ℝ) + 1000) : ℝ) : ℂ)).im = 0 := by
    intro n
    set t : ℝ := r - 1 / ((n : ℝ) + 1000)
    have htr : t ≠ r := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1000) := by positivity
      linarith
    have htrC : (t : ℂ) ≠ (r : ℂ) := Complex.ofReal_injective.ne htr
    have ht_abs : |t| ≤ R0 := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1000) := by positivity
      have h2 : 1 / ((n : ℝ) + 1000) ≤ 1 / 1000 := by
        gcongr; linarith
      rw [abs_of_nonneg (by linarith)]
      have ht_le : t ≤ r := by dsimp only [t]; linarith
      linarith [hrR]
    have hv_im : (vFun (t : ℂ)).im = 0 := vFun_real ht_abs
    have hv_eq : vFun (t : ℂ) = ((vFun (t : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hv_im]
    rw [Phi_eq_div htrC]
    unfold delta2Fun p1Fun p0Fun
    rw [hv_eq]
    have hreal : ((-1 + (t : ℂ) ^ 3 + (t : ℂ) ^ 2 * ↑(vFun ↑t).re) ^ 2 -
        4 * ((t : ℂ) / (1 - ↑(vFun ↑t).re))) / (1 - (t : ℂ) / (r : ℂ)) =
        ((((-1 + t ^ 3 + t ^ 2 * (vFun ↑t).re) ^ 2 -
          4 * (t / (1 - (vFun ↑t).re))) / (1 - t / r) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hzero n).symm)

private lemma real_constants_props {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    (f0Fun r (r : ℂ) = (tauReal r : ℂ)) ∧
    (g0Fun r (r : ℂ) = (-(BReal r) : ℂ)) ∧
    (a0Fun r (r : ℂ) = (-(P0yyReal r * BReal r) : ℂ)) ∧
    (Q0 (r : ℂ) (tauReal r : ℂ) = (Q0Real r : ℂ)) ∧
    (0 < BReal r) ∧ (0 < betaReal r) ∧ (P0yyReal r < 0) ∧ (Q0Real r < 0) := by
  have hr0 : 0 < r := by linarith
  have hrR : r ≤ R0 := hr_hi.trans (by norm_num [R0])
  have hrC : ‖(r : ℂ)‖ ≤ R0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hrR
  have hv_im : (vFun (r : ℂ)).im = 0 := vFun_real (by rw [abs_of_pos hr0]; exact hrR)
  set vr : ℝ := (vFun (r : ℂ)).re
  have hv_eq : vFun (r : ℂ) = (vr : ℂ) := Complex.ext rfl (by simp [hv_im])
  have hvr_abs : |vr| ≤ 8 / 100 := by
    have := norm_vFun_real_le hr0.le hr_hi
    rw [hv_eq, Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have hvr_lo : -(8 / 100 : ℝ) ≤ vr := (abs_le.mp hvr_abs).1
  have hvr_hi : vr ≤ 8 / 100 := (abs_le.mp hvr_abs).2
  have hp1_eq : p1Fun (r : ℂ) = ((-1 + r ^ 3 + r ^ 2 * vr : ℝ) : ℂ) := by
    unfold p1Fun; rw [hv_eq]; push_cast; rfl
  have hp0_eq : p0Fun (r : ℂ) = ((r / (1 - vr) : ℝ) : ℂ) := by
    unfold p0Fun; rw [hv_eq]; push_cast; rfl
  have hw3_eq : w3Fun (r : ℂ) = ((r ^ 2 * (-1 + vr) : ℝ) : ℂ) := by
    unfold w3Fun uFun; rw [hv_eq]; push_cast; rfl
  have hp1_re : (p1Fun (r : ℂ)).re = -1 + r ^ 3 + r ^ 2 * vr := by rw [hp1_eq, Complex.ofReal_re]
  have hp0_re : (p0Fun (r : ℂ)).re = r / (1 - vr) := by rw [hp0_eq, Complex.ofReal_re]
  have hp0_pos : 0 < (p0Fun (r : ℂ)).re := by rw [hp0_re]; exact div_pos hr0 (by linarith)
  have hPhi_im := Phi_r_im_zero hr_lo hr_hi hQ
  have hPhi_re : (16 / 100 : ℝ) ≤ (Phi r (r : ℂ)).re := Phi_re_ge hr_lo hr_hi hQ hrC
  have hPhi_pos : 0 < (Phi r (r : ℂ)).re := by linarith
  have hPhi_eq : Phi r (r : ℂ) = ((Phi r (r : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hPhi_im])
  have hsp_eq : sqrtPhi r (r : ℂ) = ((Real.sqrt (Phi r (r : ℂ)).re : ℝ) : ℂ) := by
    unfold sqrtPhi
    set p : ℝ := (Phi r (r : ℂ)).re
    have hp_pos : 0 < p := hPhi_pos
    rw [hPhi_eq, ← Complex.ofReal_log hp_pos.le]
    have : (((Real.log p : ℝ) : ℂ) / 2) = (((Real.log p / 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [this, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos]
    ring_nf
  have hf0_eq : f0Fun r (r : ℂ) = (tauReal r : ℂ) := by
    unfold f0Fun tauReal; rw [hp1_eq, hp0_eq, Complex.ofReal_re, Complex.ofReal_re]; push_cast; rfl
  have hg0_eq : g0Fun r (r : ℂ) = (-(BReal r) : ℂ) := by
    unfold g0Fun BReal; rw [hsp_eq, hp0_eq, Complex.ofReal_re]; push_cast; ring
  have hB_pos : 0 < BReal r := by
    unfold BReal; exact div_pos (Real.sqrt_pos.mpr hPhi_pos) (by linarith)
  -- Check `P0yy(r, τ) = -2 p0(r) (1 - w3(r) τ)` and `a0(r) = -P0yy(r, τ) * B`
  have ha0_eq : a0Fun r (r : ℂ) = (-(P0yyReal r * BReal r) : ℂ) := by
    have h1v : 1 - vFun (r : ℂ) ≠ 0 := one_sub_vFun_ne_zero hrC
    have hu := uFun_eq hrC
    have hc2 : -(r : ℂ) + (r : ℂ) ^ 2 + (r : ℂ) ^ 3 = w3Fun (r : ℂ) * p1Fun (r : ℂ) - p0Fun (r : ℂ) := by
      have h1 : (-(r : ℂ) + (r : ℂ) ^ 2 + (r : ℂ) ^ 3 -
          (w3Fun (r : ℂ) * p1Fun (r : ℂ) - p0Fun (r : ℂ))) * (1 - vFun (r : ℂ)) =
          (r : ℂ) * ((r : ℂ) ^ 3 * (uFun (r : ℂ)) ^ 3 -
            (r : ℂ) * (1 - (r : ℂ) ^ 2 - (r : ℂ) ^ 3) * (uFun (r : ℂ)) ^ 2 +
            (1 - (r : ℂ) - (r : ℂ) ^ 2) * uFun (r : ℂ) + 1) := by
        unfold w3Fun p1Fun p0Fun uFun; field_simp [h1v]; ring
      rw [hu, mul_zero] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h1v)
    have hc3 : -(r : ℂ) ^ 3 = w3Fun (r : ℂ) * p0Fun (r : ℂ) := by
      unfold w3Fun p0Fun uFun; field_simp [h1v]; ring
    have hP0yy_C : (P0yyReal r : ℂ) = -2 * p0Fun (r : ℂ) * (1 - w3Fun (r : ℂ) * f0Fun r (r : ℂ)) := by
      have hp0_ne : p0Fun (r : ℂ) ≠ 0 := by
        rw [hp0_eq]; exact Complex.ofReal_ne_zero.mpr (by rw [← hp0_re]; exact hp0_pos.ne')
      have h1 : (P0yyReal r : ℂ) = -6 * (r : ℂ) ^ 3 * f0Fun r (r : ℂ) +
          2 * (-(r : ℂ) + (r : ℂ) ^ 2 + (r : ℂ) ^ 3) := by
        rw [hf0_eq]; unfold P0yyReal; push_cast; rfl
      rw [h1, show -6 * (r : ℂ) ^ 3 = 6 * (-(r : ℂ) ^ 3) by ring, hc3, hc2]
      unfold f0Fun; field_simp [hp0_ne]; ring
    have hB_C : (BReal r : ℂ) = sqrtPhi r (r : ℂ) / (2 * p0Fun (r : ℂ)) := by
      unfold BReal; rw [hsp_eq, hp0_eq, Complex.ofReal_re]; push_cast; rfl
    have hp0_ne : p0Fun (r : ℂ) ≠ 0 := by
      rw [hp0_eq]; exact Complex.ofReal_ne_zero.mpr (by rw [← hp0_re]; exact hp0_pos.ne')
    unfold a0Fun
    rw [show (-(P0yyReal r * BReal r) : ℂ) = -(P0yyReal r : ℂ) * (BReal r : ℂ) by ring]
    rw [hP0yy_C, hB_C]
    field_simp [hp0_ne]
  -- Bounds on `tauReal r ∈ [174/100, 208/100]`
  have hden_pos : 0 < 2 * (r / (1 - vr)) := mul_pos two_pos (div_pos hr0 (by linarith))
  have htau_lo : (174 / 100 : ℝ) ≤ tauReal r := by
    unfold tauReal
    rw [hp1_re, hp0_re]
    have h1 : (977 / 1000 : ℝ) ≤ -(-1 + r ^ 3 + r ^ 2 * vr) := by
      have hr3 : r ^ 3 ≤ (2576 / 10000 : ℝ) ^ 3 := by gcongr
      have hr2 : r ^ 2 ≤ (2576 / 10000 : ℝ) ^ 2 := by gcongr
      have hrv : r ^ 2 * vr ≤ (2576 / 10000 : ℝ) ^ 2 * (8 / 100) := by
        have h1' : r ^ 2 * vr ≤ r ^ 2 * (8 / 100) := mul_le_mul_of_nonneg_left hvr_hi (sq_nonneg r)
        nlinarith only [h1', hr2]
      nlinarith only [hr3, hrv]
    have h2 : 2 * (r / (1 - vr)) ≤ 56 / 100 := by
      rw [show 2 * (r / (1 - vr)) = (2 * r) / (1 - vr) by ring, div_le_iff₀ (by linarith)]
      nlinarith only [hr_hi, hvr_hi]
    rw [le_div_iff₀ hden_pos]
    nlinarith only [h1, h2]
  have htau_hi : tauReal r ≤ 208 / 100 := by
    unfold tauReal
    rw [hp1_re, hp0_re]
    have h1 : -(-1 + r ^ 3 + r ^ 2 * vr) ≤ 99 / 100 := by
      have hr3 : (2575 / 10000 : ℝ) ^ 3 ≤ r ^ 3 := by gcongr
      have hr2 : r ^ 2 ≤ (2576 / 10000 : ℝ) ^ 2 := by gcongr
      have hrv : -((2576 / 10000 : ℝ) ^ 2 * (8 / 100)) ≤ r ^ 2 * vr := by
        have h1' : r ^ 2 * (-(8 / 100)) ≤ r ^ 2 * vr := mul_le_mul_of_nonneg_left hvr_lo (sq_nonneg r)
        nlinarith only [h1', hr2]
      nlinarith only [hr3, hrv]
    have h2 : (476 / 1000 : ℝ) ≤ 2 * (r / (1 - vr)) := by
      rw [show 2 * (r / (1 - vr)) = (2 * r) / (1 - vr) by ring, le_div_iff₀ (by linarith)]
      nlinarith only [hr_lo, hvr_lo]
    rw [div_le_iff₀ hden_pos]
    nlinarith only [h1, h2]
  have hP0yy_neg : P0yyReal r < 0 := by
    unfold P0yyReal
    have hr3 : (0 : ℝ) < r ^ 3 := by positivity
    have htau_pos : (0 : ℝ) < tauReal r := by linarith
    have hr2 : r ^ 2 ≤ (2576 / 10000 : ℝ) ^ 2 := by gcongr
    have hr3' : r ^ 3 ≤ (2576 / 10000 : ℝ) ^ 3 := by gcongr
    nlinarith only [hr_lo, hr2, hr3, hr3', htau_pos]
  have hQ0_neg : Q0Real r < 0 := by
    unfold Q0Real
    have hfac : r ^ 3 * tauReal r ^ 3 - (r ^ 2 + r ^ 3) * tauReal r ^ 2 +
        (r ^ 2 + r ^ 3) * tauReal r =
        r ^ 2 * tauReal r * (r * tauReal r ^ 2 - (1 + r) * tauReal r + (1 + r)) := by ring
    rw [hfac]
    have hquad : r * tauReal r ^ 2 - (1 + r) * tauReal r + (1 + r) < 0 := by
      have hprod : (tauReal r - 174 / 100) * (tauReal r - 208 / 100) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have htau2 : tauReal r ^ 2 ≤ (382 / 100) * tauReal r - 36192 / 10000 := by
        nlinarith only [hprod]
      nlinarith only [htau2, hr_lo, hr_hi, htau_lo, htau_hi]
    have hpos : 0 < r ^ 2 * tauReal r := mul_pos (sq_pos_of_pos hr0) (by linarith)
    exact mul_neg_of_pos_of_neg hpos hquad
  have hbeta_pos : 0 < betaReal r := by
    unfold betaReal
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hP0yy_neg (sq_pos_of_pos hB_pos))
  have hQ0_C : Q0 (r : ℂ) (tauReal r : ℂ) = (Q0Real r : ℂ) := by
    unfold Q0 Q0Real; push_cast; rfl
  exact ⟨hf0_eq, hg0_eq, ha0_eq, hQ0_C, hB_pos, hbeta_pos, hP0yy_neg, hQ0_neg⟩

/-- Exact formula for `(PGPair r k r).1` (`k ≥ 1`): `2 * B * catalan (k - 1) * (β / 4) ^ k`. -/
private lemma PGPair_fst_at_r {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0) :
    ∀ k : ℕ, 1 ≤ k →
      (PGPair r k (r : ℂ)).1 =
        (2 * BReal r * (catalan (k - 1) : ℝ) * (betaReal r / 4) ^ k : ℝ) := by
  obtain ⟨hf0, _, ha0, hQ0C, hB_pos, _, hP0yy_neg, _⟩ := real_constants_props hr_lo hr_hi hQ
  have hr0 : 0 < r := by linarith
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hs0 : (1 : ℂ) - (r : ℂ) / (r : ℂ) = 0 := by simp [div_self hrc0]
  have hden_r : den0Fun r (r : ℂ) = a0Fun r (r : ℂ) ^ 2 := by
    unfold den0Fun; rw [hs0, mul_zero, sub_zero]
  have ha0_ne : a0Fun r (r : ℂ) ≠ 0 := by
    rw [ha0]
    exact neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hP0yy_neg.ne)
      (Complex.ofReal_ne_zero.mpr hB_pos.ne'))
  have hinv_a0 : a0Fun r (r : ℂ) / den0Fun r (r : ℂ) = (a0Fun r (r : ℂ))⁻¹ := by
    rw [hden_r, sq]; field_simp [ha0_ne]
  have hP0_fst : (PGPair r 0 (r : ℂ)).1 = (tauReal r : ℂ) := by
    rw [PGPair_zero]; exact hf0
  have hsqSc_fst : ∀ m : ℕ, 1 ≤ m →
      (pSqScaled 0 (fun j => PGPair r j (r : ℂ)) m).1 =
        2 * (tauReal r : ℂ) * (PGPair r m (r : ℂ)).1 := by
    intro m hm
    unfold pSqScaled pSum
    dsimp only
    have h1 : Finset.range (m + 1) = insert m (Finset.range m) := Finset.range_add_one
    rw [h1, Finset.sum_insert Finset.notMem_range_self, Nat.sub_self]
    have h2 : Finset.range m = insert 0 (Finset.Ioo 0 m) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [h2, Finset.sum_insert (by simp), Nat.sub_zero]
    have hmid : ∑ i ∈ Finset.Ioo 0 m,
        (pMulTPow 0 (expT m - (expT i + expT (m - i)))
          (pMul 0 (PGPair r i (r : ℂ)) (PGPair r (m - i) (r : ℂ)))).1 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 := (Finset.mem_Ioo.mp hi).1
      have hi2 := (Finset.mem_Ioo.mp hi).2
      have hlt := expT_add_lt_expT hi1 hi2
      exact pMulTPow_zero_fst _ (by omega) _
    rw [hmid, add_zero]
    simp only [expT, add_zero, zero_add, Nat.sub_self, pMulTPow, pMul, zero_mul, add_zero, hP0_fst]
    ring
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        -- Base case `k = 1`
        have hIoo01 : Finset.Ioo 0 1 = ∅ := by decide
        rw [PGPair_succ, hs0]
        simp only [pMul, zero_mul, add_zero, pNeg, pAdd, pSub, pScale, pCuRemScaled, pSqRem,
          pCuScaled, pSqScaled, pSum, expT, Nat.sub_self, pMulTPow, hIoo01,
          Finset.sum_empty, Finset.range_one, Finset.sum_singleton,
          mul_zero, zero_add, hP0_fst]
        rw [hinv_a0]
        have hQ_eq : -((r : ℂ) ^ 3 * ((tauReal r : ℂ) * ((tauReal r : ℂ) * (tauReal r : ℂ))) -
            ((r : ℂ) ^ 2 + (r : ℂ) ^ 3) * ((tauReal r : ℂ) * (tauReal r : ℂ)) +
            ((r : ℂ) ^ 2 + (r : ℂ) ^ 3) * (tauReal r : ℂ)) = -(Q0Real r : ℂ) := by
          rw [← hQ0C]; unfold Q0; ring
        rw [hQ_eq, ha0]
        simp only [catalan_zero, Nat.cast_one, mul_one, pow_one]
        unfold betaReal
        have hP0yy_ne : (P0yyReal r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0yy_neg.ne
        have hB_ne : (BReal r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
        push_cast
        field_simp [hP0yy_ne, hB_ne]
        ring
      | succ k =>
        -- Inductive step `k + 2` (with `m = k + 1 ≥ 1`)
        set m := k + 1
        have hm1 : 1 ≤ m := Nat.succ_pos k
        have hexp_diff : 2 * m - expT m = 1 := by simp [m, expT]; omega
        rw [PGPair_succ, hs0]
        simp only [pMul, zero_mul, add_zero, pNeg, pAdd, pScale, hexp_diff, pMulTPow, pMulT]
        rw [hinv_a0]
        -- Simplify `(pSqRem 0 P (m + 1)).1` and `(pCuRemScaled 0 P m).1`
        have hsqR : (pSqRem 0 (fun j => PGPair r j (r : ℂ)) (m + 1)).1 =
            ∑ i ∈ Finset.Ioo 0 (m + 1), (PGPair r i (r : ℂ)).1 * (PGPair r (m + 1 - i) (r : ℂ)).1 := by
          unfold pSqRem pSum; simp [pMul]
        have hcuR : (pCuRemScaled 0 (fun j => PGPair r j (r : ℂ)) m).1 =
            3 * (tauReal r : ℂ) *
            ∑ i ∈ Finset.Ioo 0 (m + 1), (PGPair r i (r : ℂ)).1 * (PGPair r (m + 1 - i) (r : ℂ)).1 := by
          unfold pCuRemScaled pAdd pSum
          dsimp only
          simp only [pMul, zero_mul, add_zero, hP0_fst, hsqR]
          have h2 : ∑ i ∈ Finset.Ioo 0 (m + 1),
              (PGPair r i (r : ℂ)).1 * (pSqScaled 0 (fun j => PGPair r j (r : ℂ)) (m + 1 - i)).1 =
              2 * (tauReal r : ℂ) * ∑ i ∈ Finset.Ioo 0 (m + 1),
                (PGPair r i (r : ℂ)).1 * (PGPair r (m + 1 - i) (r : ℂ)).1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi1 := (Finset.mem_Ioo.mp hi).1
            have hi2 := (Finset.mem_Ioo.mp hi).2
            rw [hsqSc_fst (m + 1 - i) (by omega)]
            ring
          rw [h2]; ring
        rw [hcuR, hsqR]
        -- Evaluate the sum using `ih` and `catalan_succ'`
        have hsum_cat :
            ∑ i ∈ Finset.Ioo 0 (m + 1), (PGPair r i (r : ℂ)).1 * (PGPair r (m + 1 - i) (r : ℂ)).1 =
            ((4 * BReal r ^ 2 * (catalan m : ℝ) * (betaReal r / 4) ^ (m + 1) : ℝ) : ℂ) := by
          have hrew : ∑ i ∈ Finset.Ioo 0 (m + 1),
              (PGPair r i (r : ℂ)).1 * (PGPair r (m + 1 - i) (r : ℂ)).1 =
              ∑ j ∈ Finset.range m,
                (PGPair r (j + 1) (r : ℂ)).1 * (PGPair r (m - j) (r : ℂ)).1 := by
            refine Finset.sum_nbij (fun i => i - 1) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_Ioo] at hi; simp only [Finset.mem_range]; omega
            · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_coe, Finset.mem_Ioo] at hi₁ hi₂
              dsimp only at h; omega
            · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩),
                by dsimp only; omega⟩
            · intro i hi; simp only [Finset.mem_Ioo] at hi
              have h1 : i - 1 + 1 = i := by omega
              have h2 : m - (i - 1) = m + 1 - i := by omega
              rw [h1, h2]
          rw [hrew]
          have hterm : ∑ j ∈ Finset.range m,
              (PGPair r (j + 1) (r : ℂ)).1 * (PGPair r (m - j) (r : ℂ)).1 =
              ∑ j ∈ Finset.range m,
                (((2 * BReal r * (catalan j : ℝ) * (betaReal r / 4) ^ (j + 1)) *
                  (2 * BReal r * (catalan (m - 1 - j) : ℝ) * (betaReal r / 4) ^ (m - j)) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            rw [ih (j + 1) (by omega) (by omega), ih (m - j) (by omega) (by omega)]
            have hsub : m - j - 1 = m - 1 - j := by omega
            rw [Nat.add_sub_cancel, hsub]; push_cast; rfl
          rw [hterm, ← Complex.ofReal_sum]
          congr 1
          have hcat : (catalan m : ℝ) =
              ∑ j ∈ Finset.range m, (catalan j : ℝ) * (catalan (m - 1 - j) : ℝ) := by
            have h1 := catalan_succ' k
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => catalan a * catalan b) k] at h1
            have hcast : (catalan (k + 1) : ℝ) =
                ∑ j ∈ Finset.range (k + 1), (catalan j : ℝ) * (catalan (k - j) : ℝ) := by
              exact_mod_cast h1
            simpa [m] using hcast
          rw [hcat, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have hpow : (betaReal r / 4) ^ (j + 1) * (betaReal r / 4) ^ (m - j) =
              (betaReal r / 4) ^ (m + 1) := by
            rw [← pow_add]; congr 1; omega
          linear_combination (4 * BReal r ^ 2 * (catalan j : ℝ) * (catalan (m - 1 - j) : ℝ)) * hpow
        rw [hsum_cat, ha0]
        have hP0yy_C : -((r : ℂ) ^ 3) * (3 * (tauReal r : ℂ)) + (-(r : ℂ) + (r : ℂ) ^ 2 + (r : ℂ) ^ 3) =
            (P0yyReal r : ℂ) / 2 := by
          unfold P0yyReal; push_cast; ring
        have hP0yy_ne : (P0yyReal r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0yy_neg.ne
        have hB_ne : (BReal r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
        have hcomb :
            -(-(r : ℂ) ^ 3 * (3 * (tauReal r : ℂ) *
                ((4 * BReal r ^ 2 * (catalan m : ℝ) * (betaReal r / 4) ^ (m + 1) : ℝ) : ℂ)) +
              (-(r : ℂ) + (r : ℂ) ^ 2 + (r : ℂ) ^ 3) *
                ((4 * BReal r ^ 2 * (catalan m : ℝ) * (betaReal r / 4) ^ (m + 1) : ℝ) : ℂ)) =
            -((P0yyReal r : ℂ) / 2) *
              ((4 * BReal r ^ 2 * (catalan m : ℝ) * (betaReal r / 4) ^ (m + 1) : ℝ) : ℂ) := by
          linear_combination
            ((4 * BReal r ^ 2 * (catalan m : ℝ) * (betaReal r / 4) ^ (m + 1) : ℝ) : ℂ) * (-hP0yy_C)
        simp only [Nat.add_sub_cancel]
        rw [hcomb]
        push_cast
        field_simp [hP0yy_ne, hB_ne]
        ring

/-! ## Section 4: Cauchy circle transfer bounds (zero contour deformations!) -/

/-- Exact lower bound `‖1 - s * exp (θ * I)‖ ≥ 1 - s` and `≥ min(θ, 2π - θ) / π` for `s ∈ [1/2, 1)`. -/
private lemma norm_one_sub_mul_exp_sq {s θ : ℝ} :
    ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - s) ^ 2 + 4 * s * Real.sin (θ / 2) ^ 2 := by
  have h1 : ((1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - s * Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h2 : ((1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = -(s * Real.sin θ) := by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    have h2' : 2 * (θ / 2) = θ := by ring
    rw [h2'] at this
    have hcs2 := Real.cos_sq_add_sin_sq (θ / 2)
    linarith
  linear_combination s ^ 2 * hcs - 2 * s * hhalf

private lemma norm_one_sub_mul_exp_ge_sub {s θ : ℝ} (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) :
    1 - s ≤ ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have hsq := norm_one_sub_mul_exp_sq (s := s) (θ := θ)
  have h0 : 0 ≤ 4 * s * Real.sin (θ / 2) ^ 2 := by positivity
  have h1 : (1 - s) ^ 2 ≤ ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by linarith
  nlinarith [norm_nonneg ((1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))]

private lemma norm_one_sub_mul_exp_ge_theta {s θ : ℝ} (hs : 1 / 2 ≤ s)
    (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ Real.pi) :
    θ / Real.pi ≤ ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have hsq := norm_one_sub_mul_exp_sq (s := s) (θ := θ)
  have hsin : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hsin2 : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have hpos : 0 ≤ θ / Real.pi := div_nonneg hθ1 Real.pi_pos.le
    have heq : (2 / Real.pi) * (θ / 2) = θ / Real.pi := by ring
    rw [heq] at hsin
    nlinarith
  have h1 : (θ / Real.pi) ^ 2 ≤ 4 * s * Real.sin (θ / 2) ^ 2 := by nlinarith
  have h2 : (θ / Real.pi) ^ 2 ≤ ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
    nlinarith
  have hpos : 0 ≤ θ / Real.pi := div_nonneg hθ1 Real.pi_pos.le
  nlinarith [norm_nonneg ((1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))]

private lemma norm_one_sub_mul_exp_ge_two_pi_sub {s θ : ℝ} (hs : 1 / 2 ≤ s)
    (hθ1 : Real.pi ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    (2 * Real.pi - θ) / Real.pi ≤ ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have hsq := norm_one_sub_mul_exp_sq (s := s) (θ := θ)
  have hsin_eq : Real.sin (θ / 2) = Real.sin ((2 * Real.pi - θ) / 2) := by
    rw [show (2 * Real.pi - θ) / 2 = Real.pi - θ / 2 by ring, Real.sin_pi_sub]
  rw [hsin_eq] at hsq
  have hsin : (2 / Real.pi) * ((2 * Real.pi - θ) / 2) ≤ Real.sin ((2 * Real.pi - θ) / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have heq : (2 / Real.pi) * ((2 * Real.pi - θ) / 2) = (2 * Real.pi - θ) / Real.pi := by ring
  rw [heq] at hsin
  have hpos : 0 ≤ (2 * Real.pi - θ) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  have hsin2 : ((2 * Real.pi - θ) / Real.pi) ^ 2 ≤ Real.sin ((2 * Real.pi - θ) / 2) ^ 2 := by
    nlinarith
  have h2 : ((2 * Real.pi - θ) / Real.pi) ^ 2 ≤
      ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))]

/-- Cauchy circle integral norm bound for the `n`-th Taylor coefficient at `0`. -/
private lemma cauchy_taylor_norm_le {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ)) (n : ℕ) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * ρ ^ n ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ := by
  have hcauchy := hf.circleIntegral_one_div_sub_center_pow_smul hρ n
  simp only [sub_zero, smul_eq_mul] at hcauchy
  have hcircle :
      ∮ z in C(0, ρ), (1 / z ^ (n + 1)) * f z =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I / ((ρ : ℂ) ^ n * Complex.exp ((θ : ℂ) * Complex.I) ^ n)) *
          f (circleMap 0 ρ θ) := by
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [deriv_circleMap, circleMap]
    simp only [zero_add, smul_eq_mul]
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [mul_pow, pow_succ, pow_succ]
    field_simp [hρC, hexp]
  rw [hcircle] at hcauchy
  have hnorm_lhs :
      ‖(2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n f 0‖ =
        (2 * Real.pi) * ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ := by
    rw [show (2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n f 0 =
        (2 * Real.pi * Complex.I) * (iteratedDeriv n f 0 / (n.factorial : ℂ)) by ring]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp [mul_assoc]
  have hnorm_int :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I / ((ρ : ℂ) ^ n * Complex.exp ((θ : ℂ) * Complex.I) ^ n)) *
          f (circleMap 0 ρ θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ / ρ ^ n := by
    calc _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖(Complex.I / ((ρ : ℂ) ^ n * Complex.exp ((θ : ℂ) * Complex.I) ^ n)) *
              f (circleMap 0 ρ θ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ / ρ ^ n := by
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [norm_mul, norm_div, Complex.norm_I, norm_mul, norm_pow, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
            Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, one_div, inv_mul_eq_div]
  rw [intervalIntegral.integral_div] at hnorm_int
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hρn : (0 : ℝ) < ρ ^ n := pow_pos hρ n
  have hle : (2 * Real.pi) * ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖) / ρ ^ n := by
    rw [← hnorm_lhs, ← hcauchy]; exact hnorm_int
  rw [le_div_iff₀ hρn] at hle
  rw [inv_mul_eq_div, le_div_iff₀ h2pi]
  linarith

private lemma one_add_inv_pow_le_exp (n : ℕ) :
    (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ n ≤ Real.exp 1 := by
  have h1 : (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
    have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    rw [heq]; linarith [Real.add_one_le_exp (1 / ((n : ℝ) + 1))]
  have hpos : (0 : ℝ) ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
  calc (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ n
      ≤ (Real.exp (1 / ((n : ℝ) + 1))) ^ n := pow_le_pow_left₀ hpos h1 n
    _ = Real.exp ((n : ℝ) * (1 / ((n : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one (by positivity)]; linarith

/-- Circle bound (Version A): `‖f x‖ ≤ C / √‖1 - x/r‖` on `B(0, r)` implies `r^m |c_m| ≤ C'`. -/
private lemma circle_coeff_bound_sqrt {f : ℂ → ℂ} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hb : ∀ x ∈ Metric.ball (0 : ℂ) r, ‖f x‖ ≤ C / Real.sqrt ‖1 - x / (r : ℂ)‖) :
    ∀ m : ℕ, ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * r ^ m ≤
      Real.exp 1 * C * (1 / Real.pi + 2) := by
  intro m
  set s : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2)
  set ρ : ℝ := r * s
  have hs0 : (1 / 2 : ℝ) ≤ s := by
    simp only [s]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hs1 : s < 1 := by
    simp only [s]; rw [div_lt_one (by positivity)]; linarith
  have hρ_pos : 0 < ρ := mul_pos hr (by linarith)
  have hρ_lt : ρ < r := by nlinarith
  have hcl : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hρ_lt
  have hcauchy := cauchy_taylor_norm_le hρ_pos (hf.mono hcl) m
  -- Bound the integral over `[0, 2π]` by splitting at `δ = 1/(m+2)`, `π`, `2π - δ`
  set δ : ℝ := 1 / ((m : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_pi : δ < Real.pi := by
    have h1 : δ ≤ 1 / 2 := by simp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.two_le_pi]
  have h1ms : 1 - s = δ := by
    simp only [s, δ]; have : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [this]; ring
  have hcont_f : ContinuousOn (fun θ : ℝ => ‖f (circleMap 0 ρ θ)‖) (Set.Icc 0 (2 * Real.pi)) := by
    have hc := (hf.mono hcl).continuousOn
    refine ContinuousOn.norm (hc.comp (continuous_circleMap 0 ρ).continuousOn fun θ _ => ?_)
    simp [Metric.mem_closedBall, dist_zero_right, circleMap, abs_of_pos hρ_pos]
  have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      IntervalIntegrable (fun θ => ‖f (circleMap 0 ρ θ)‖) volume a b := by
    intro a b ha hab hb'
    exact (hcont_f.mono (Set.Icc_subset_Icc ha hb')).intervalIntegrable_of_Icc hab
  have hpt : ∀ θ : ℝ, ‖f (circleMap 0 ρ θ)‖ ≤
      C / Real.sqrt ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    intro θ
    have hmem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) r := by
      simp [Metric.mem_ball, dist_zero_right, circleMap, abs_of_pos hρ_pos, hρ_lt]
    have hdiv : circleMap 0 ρ θ / (r : ℂ) = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [circleMap, zero_add, ρ]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      push_cast; field_simp [hrC]
    simpa [hdiv] using hb _ hmem
  have hint1 : ∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.sqrt δ := by
    have hle : ∀ θ ∈ Set.Icc (0 : ℝ) δ, ‖f (circleMap 0 ρ θ)‖ ≤ C / Real.sqrt δ := by
      intro θ _
      refine (hpt θ).trans (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hδ_pos) ?_)
      apply Real.sqrt_le_sqrt
      rw [← h1ms]
      exact norm_one_sub_mul_exp_ge_sub (by linarith) hs1.le
    calc ∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ _ in (0 : ℝ)..δ, (C / Real.sqrt δ) :=
          intervalIntegral.integral_mono_on hδ_pos.le (hint_all 0 δ le_rfl hδ_pos.le (by linarith))
            intervalIntegrable_const hle
      _ = δ * (C / Real.sqrt δ) := by simp [smul_eq_mul]; ring
      _ = C * Real.sqrt δ := by
          calc δ * (C / Real.sqrt δ) = C * (δ / Real.sqrt δ) := by ring
            _ = C * Real.sqrt δ := by
                congr 1
                have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
                rw [div_eq_iff hne, Real.mul_self_sqrt hδ_pos.le]
  have hint4 : ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.sqrt δ := by
    have hle : ∀ θ ∈ Set.Icc (2 * Real.pi - δ) (2 * Real.pi),
        ‖f (circleMap 0 ρ θ)‖ ≤ C / Real.sqrt δ := by
      intro θ _
      refine (hpt θ).trans (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr hδ_pos) ?_)
      apply Real.sqrt_le_sqrt; rw [← h1ms]
      exact norm_one_sub_mul_exp_ge_sub (by linarith) hs1.le
    calc ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ _ in (2 * Real.pi - δ)..(2 * Real.pi), (C / Real.sqrt δ) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hint_all _ _ (by linarith) (by linarith) le_rfl) intervalIntegrable_const hle
      _ = δ * (C / Real.sqrt δ) := by simp [smul_eq_mul]; ring
      _ = C * Real.sqrt δ := by
          calc δ * (C / Real.sqrt δ) = C * (δ / Real.sqrt δ) := by ring
            _ = C * Real.sqrt δ := by
                congr 1
                have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
                rw [div_eq_iff hne, Real.mul_self_sqrt hδ_pos.le]
  have hint2 : ∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖ ≤ 2 * Real.pi * C := by
    have hle : ∀ θ ∈ Set.Icc δ Real.pi,
        ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.sqrt Real.pi * (1 / Real.sqrt θ) := by
      intro θ hθ
      have hθ0 : 0 < θ := lt_of_lt_of_le hδ_pos hθ.1
      refine (hpt θ).trans ?_
      have h1 : Real.sqrt (θ / Real.pi) ≤
          Real.sqrt ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
        Real.sqrt_le_sqrt (norm_one_sub_mul_exp_ge_theta hs0 hθ0.le hθ.2)
      refine (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr (div_pos hθ0 Real.pi_pos)) h1).trans_eq ?_
      rw [Real.sqrt_div hθ0.le]
      have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hne2 : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
      field_simp [hne1, hne2]
    have hcont_g : ContinuousOn (fun θ : ℝ => C * Real.sqrt Real.pi * (1 / Real.sqrt θ))
        (Set.Icc δ Real.pi) := by
      intro θ hθ
      have hθ0 : 0 < θ := lt_of_lt_of_le hδ_pos hθ.1
      have hne : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
      fun_prop (disch := assumption)
    have hftc : ∫ θ in δ..Real.pi, (C * Real.sqrt Real.pi * (1 / Real.sqrt θ)) =
        (2 * C * Real.sqrt Real.pi * Real.sqrt Real.pi) -
        (2 * C * Real.sqrt Real.pi * Real.sqrt δ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ =>
          2 * C * Real.sqrt Real.pi * Real.sqrt θ) (fun θ hθ => ?_)
        (hcont_g.intervalIntegrable_of_Icc hδ_lt_pi.le)
      have hθ_mem : θ ∈ Set.Icc δ Real.pi := by rwa [Set.uIcc_of_le hδ_lt_pi.le] at hθ
      have hθ0 : 0 < θ := lt_of_lt_of_le hδ_pos hθ_mem.1
      have hd := (Real.hasDerivAt_sqrt hθ0.ne').const_mul (2 * C * Real.sqrt Real.pi)
      refine hd.congr_deriv ?_
      have hne : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
      field_simp [hne]
    calc ∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ θ in δ..Real.pi, (C * Real.sqrt Real.pi * (1 / Real.sqrt θ)) :=
          intervalIntegral.integral_mono_on hδ_lt_pi.le
            (hint_all _ _ hδ_pos.le hδ_lt_pi.le (by linarith))
            (hcont_g.intervalIntegrable_of_Icc hδ_lt_pi.le) hle
      _ = 2 * C * (Real.sqrt Real.pi * Real.sqrt Real.pi) -
            2 * C * Real.sqrt Real.pi * Real.sqrt δ := by rw [hftc]; ring
      _ ≤ 2 * Real.pi * C := by
          rw [Real.mul_self_sqrt Real.pi_pos.le]
          have : 0 ≤ 2 * C * Real.sqrt Real.pi * Real.sqrt δ := by positivity
          linarith
  have hint3 : ∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖ ≤ 2 * Real.pi * C := by
    have hle : ∀ θ ∈ Set.Icc Real.pi (2 * Real.pi - δ),
        ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.sqrt Real.pi * (1 / Real.sqrt (2 * Real.pi - θ)) := by
      intro θ hθ
      have hθ0 : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
      refine (hpt θ).trans ?_
      have h1 : Real.sqrt ((2 * Real.pi - θ) / Real.pi) ≤
          Real.sqrt ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
        Real.sqrt_le_sqrt (norm_one_sub_mul_exp_ge_two_pi_sub hs0 hθ.1 (by linarith [hθ.2]))
      refine (div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr (div_pos hθ0 Real.pi_pos)) h1).trans_eq ?_
      rw [Real.sqrt_div hθ0.le]
      have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hne2 : Real.sqrt (2 * Real.pi - θ) ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
      field_simp [hne1, hne2]
    have hcont_g : ContinuousOn (fun θ : ℝ =>
        C * Real.sqrt Real.pi * (1 / Real.sqrt (2 * Real.pi - θ)))
        (Set.Icc Real.pi (2 * Real.pi - δ)) := by
      intro θ hθ
      have hθ0 : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
      have hne : Real.sqrt (2 * Real.pi - θ) ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
      fun_prop (disch := assumption)
    have hftc : ∫ θ in Real.pi..(2 * Real.pi - δ),
          (C * Real.sqrt Real.pi * (1 / Real.sqrt (2 * Real.pi - θ))) =
        (-2 * C * Real.sqrt Real.pi * Real.sqrt δ) -
        (-2 * C * Real.sqrt Real.pi * Real.sqrt Real.pi) := by
      have hsub_le : Real.pi ≤ 2 * Real.pi - δ := by linarith
      have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ =>
          -2 * C * Real.sqrt Real.pi * Real.sqrt (2 * Real.pi - θ)) (fun θ hθ => by
        have hθ_mem : θ ∈ Set.Icc Real.pi (2 * Real.pi - δ) := by
          rwa [Set.uIcc_of_le hsub_le] at hθ
        have hθ0 : 0 < 2 * Real.pi - θ := by linarith [hθ_mem.2]
        have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi - x) (-1) θ := by
          simpa using (hasDerivAt_id θ).const_sub (2 * Real.pi)
        have hd := ((Real.hasDerivAt_sqrt hθ0.ne').comp θ hlin).const_mul (-2 * C * Real.sqrt Real.pi)
        refine hd.congr_deriv ?_
        have hne : Real.sqrt (2 * Real.pi - θ) ≠ 0 := (Real.sqrt_pos.mpr hθ0).ne'
        field_simp [hne]) (hcont_g.intervalIntegrable_of_Icc hsub_le)
      simpa [show 2 * Real.pi - (2 * Real.pi - δ) = δ by ring,
        show 2 * Real.pi - Real.pi = Real.pi by ring] using hraw
    have hsub_le : Real.pi ≤ 2 * Real.pi - δ := by linarith
    calc ∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ θ in Real.pi..(2 * Real.pi - δ),
            (C * Real.sqrt Real.pi * (1 / Real.sqrt (2 * Real.pi - θ))) :=
          intervalIntegral.integral_mono_on hsub_le
            (hint_all _ _ Real.pi_pos.le hsub_le (by linarith))
            (hcont_g.intervalIntegrable_of_Icc hsub_le) hle
      _ = 2 * C * (Real.sqrt Real.pi * Real.sqrt Real.pi) -
            2 * C * Real.sqrt Real.pi * Real.sqrt δ := by
          rw [hftc]; ring_nf
      _ ≤ 2 * Real.pi * C := by
          rw [Real.mul_self_sqrt Real.pi_pos.le]
          have : 0 ≤ 2 * C * Real.sqrt Real.pi * Real.sqrt δ := by positivity
          linarith
  have hsplit :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ =
        (∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 0 δ le_rfl hδ_pos.le (by linarith))
      (hint_all δ (2 * Real.pi) hδ_pos.le (by linarith) le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all δ Real.pi hδ_pos.le hδ_lt_pi.le (by linarith))
      (hint_all Real.pi (2 * Real.pi) Real.pi_pos.le (by linarith) le_rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all Real.pi (2 * Real.pi - δ) Real.pi_pos.le (by linarith) (by linarith))
      (hint_all (2 * Real.pi - δ) (2 * Real.pi) (by linarith) (by linarith) le_rfl)
    linarith
  have hδ_le1 : Real.sqrt δ ≤ 1 := by
    have : δ ≤ 1 := by simp only [δ]; rw [div_le_one (by positivity)]; linarith
    simpa using Real.sqrt_le_sqrt this
  have htot : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤
      C * (1 / Real.pi + 2) := by
    rw [hsplit]
    have hCδ : C * Real.sqrt δ ≤ C := by simpa using mul_le_mul_of_nonneg_left hδ_le1 hC
    have hsum : (∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖) ≤
        2 * C + 4 * Real.pi * C := by linarith [hint1, hint2, hint3, hint4, hCδ]
    have hinv_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * C + 4 * Real.pi * C) := by gcongr
      _ = C * (1 / Real.pi + 2) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi]; ring
  have hratio : r ^ m = (1 / s) ^ m * ρ ^ m := by
    have hs_ne : s ≠ 0 := by linarith
    simp only [ρ]
    rw [mul_pow, ← mul_assoc, mul_comm ((1 / s) ^ m) (r ^ m), mul_assoc, ← mul_pow,
      one_div_mul_cancel hs_ne, one_pow, mul_one]
  have h1s : (1 / s) ^ m ≤ Real.exp 1 := by
    have : 1 / s = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by simp only [s]; rw [one_div_div]
    rw [this]; exact one_add_inv_pow_le_exp m
  rw [hratio]
  calc ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ((1 / s) ^ m * ρ ^ m)
      = (1 / s) ^ m * (‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ρ ^ m) := by ring
    _ ≤ Real.exp 1 * (C * (1 / Real.pi + 2)) := by
        have h1 : 0 ≤ ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ρ ^ m := by positivity
        have h2 : 0 ≤ (1 / s) ^ m := by positivity
        have h3 := hcauchy.trans htot
        nlinarith [Real.exp_pos 1]
    _ = Real.exp 1 * C * (1 / Real.pi + 2) := by ring

/-- Circle bound (Version B, `p = 1`): `‖f x‖ ≤ C / ‖1 - x/r‖` gives `r^m |c_m| ≤ C' * (1 + log(π(m+2)))`. -/
private lemma circle_coeff_bound_one {f : ℂ → ℂ} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hb : ∀ x ∈ Metric.ball (0 : ℂ) r, ‖f x‖ ≤ C / ‖1 - x / (r : ℂ)‖) :
    ∀ m : ℕ, ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * r ^ m ≤
      Real.exp 1 * C * (1 / Real.pi + Real.log (Real.pi * ((m : ℝ) + 2))) := by
  intro m
  set s : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2)
  set ρ : ℝ := r * s
  have hs0 : (1 / 2 : ℝ) ≤ s := by
    simp only [s]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hs1 : s < 1 := by
    simp only [s]; rw [div_lt_one (by positivity)]; linarith
  have hρ_pos : 0 < ρ := mul_pos hr (by linarith)
  have hρ_lt : ρ < r := by nlinarith
  have hcl : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hρ_lt
  have hcauchy := cauchy_taylor_norm_le hρ_pos (hf.mono hcl) m
  set δ : ℝ := 1 / ((m : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_pi : δ < Real.pi := by
    have h1 : δ ≤ 1 / 2 := by simp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.two_le_pi]
  have h1ms : 1 - s = δ := by
    simp only [s, δ]; have : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [this]; ring
  have hcont_f : ContinuousOn (fun θ : ℝ => ‖f (circleMap 0 ρ θ)‖) (Set.Icc 0 (2 * Real.pi)) := by
    have hc := (hf.mono hcl).continuousOn
    refine ContinuousOn.norm (hc.comp (continuous_circleMap 0 ρ).continuousOn fun θ _ => ?_)
    simp [Metric.mem_closedBall, dist_zero_right, circleMap, abs_of_pos hρ_pos]
  have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      IntervalIntegrable (fun θ => ‖f (circleMap 0 ρ θ)‖) volume a b := by
    intro a b ha hab hb'
    exact (hcont_f.mono (Set.Icc_subset_Icc ha hb')).intervalIntegrable_of_Icc hab
  have hpt : ∀ θ : ℝ, ‖f (circleMap 0 ρ θ)‖ ≤
      C / ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    intro θ
    have hmem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) r := by
      simp [Metric.mem_ball, dist_zero_right, circleMap, abs_of_pos hρ_pos, hρ_lt]
    have hdiv : circleMap 0 ρ θ / (r : ℂ) = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [circleMap, zero_add, ρ]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      push_cast; field_simp [hrC]
    simpa [hdiv] using hb _ hmem
  have hint1 : ∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖ ≤ C := by
    have hle : ∀ θ ∈ Set.Icc (0 : ℝ) δ, ‖f (circleMap 0 ρ θ)‖ ≤ C / δ := by
      intro θ _
      refine (hpt θ).trans (div_le_div_of_nonneg_left hC hδ_pos ?_)
      rw [← h1ms]; exact norm_one_sub_mul_exp_ge_sub (by linarith) hs1.le
    calc ∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ _ in (0 : ℝ)..δ, (C / δ) :=
          intervalIntegral.integral_mono_on hδ_pos.le (hint_all 0 δ le_rfl hδ_pos.le (by linarith))
            intervalIntegrable_const hle
      _ = δ * (C / δ) := by simp [smul_eq_mul]; ring
      _ = C := mul_div_cancel₀ C hδ_pos.ne'
  have hint4 : ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤ C := by
    have hle : ∀ θ ∈ Set.Icc (2 * Real.pi - δ) (2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤ C / δ := by
      intro θ _
      refine (hpt θ).trans (div_le_div_of_nonneg_left hC hδ_pos ?_)
      rw [← h1ms]; exact norm_one_sub_mul_exp_ge_sub (by linarith) hs1.le
    calc ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ _ in (2 * Real.pi - δ)..(2 * Real.pi), (C / δ) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hint_all _ _ (by linarith) (by linarith) le_rfl) intervalIntegrable_const hle
      _ = δ * (C / δ) := by simp [smul_eq_mul]; ring
      _ = C := mul_div_cancel₀ C hδ_pos.ne'
  have hint2 : ∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖ ≤
      C * Real.pi * Real.log (Real.pi * ((m : ℝ) + 2)) := by
    have hle : ∀ θ ∈ Set.Icc δ Real.pi, ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.pi * θ⁻¹ := by
      intro θ hθ
      have hθ0 : 0 < θ := lt_of_lt_of_le hδ_pos hθ.1
      refine (hpt θ).trans ?_
      have h1 := norm_one_sub_mul_exp_ge_theta hs0 hθ0.le hθ.2
      refine (div_le_div_of_nonneg_left hC (div_pos hθ0 Real.pi_pos) h1).trans_eq ?_
      field_simp [hθ0.ne', Real.pi_pos.ne']
    have hcont_g : ContinuousOn (fun θ : ℝ => C * Real.pi * θ⁻¹) (Set.Icc δ Real.pi) := by
      intro θ hθ
      have hθ0 : θ ≠ 0 := (lt_of_lt_of_le hδ_pos hθ.1).ne'
      fun_prop (disch := assumption)
    have hftc : ∫ θ in δ..Real.pi, (C * Real.pi * θ⁻¹) =
        C * Real.pi * Real.log Real.pi - C * Real.pi * Real.log δ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => C * Real.pi * Real.log θ) (fun θ hθ => ?_)
        (hcont_g.intervalIntegrable_of_Icc hδ_lt_pi.le)
      have hθ_mem : θ ∈ Set.Icc δ Real.pi := by rwa [Set.uIcc_of_le hδ_lt_pi.le] at hθ
      have hθ0 : θ ≠ 0 := (lt_of_lt_of_le hδ_pos hθ_mem.1).ne'
      exact (Real.hasDerivAt_log hθ0).const_mul (C * Real.pi)
    calc ∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ θ in δ..Real.pi, (C * Real.pi * θ⁻¹) :=
          intervalIntegral.integral_mono_on hδ_lt_pi.le
            (hint_all _ _ hδ_pos.le hδ_lt_pi.le (by linarith))
            (hcont_g.intervalIntegrable_of_Icc hδ_lt_pi.le) hle
      _ = C * Real.pi * (Real.log Real.pi - Real.log δ) := by rw [hftc]; ring
      _ = C * Real.pi * Real.log (Real.pi * ((m : ℝ) + 2)) := by
          rw [← Real.log_div Real.pi_pos.ne' hδ_pos.ne']
          simp [δ, div_inv_eq_mul]
  have hint3 : ∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖ ≤
      C * Real.pi * Real.log (Real.pi * ((m : ℝ) + 2)) := by
    have hsub_le : Real.pi ≤ 2 * Real.pi - δ := by linarith
    have hle : ∀ θ ∈ Set.Icc Real.pi (2 * Real.pi - δ),
        ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.pi * (2 * Real.pi - θ)⁻¹ := by
      intro θ hθ
      have hθ0 : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
      refine (hpt θ).trans ?_
      have h1 := norm_one_sub_mul_exp_ge_two_pi_sub hs0 hθ.1 (by linarith [hθ.2])
      refine (div_le_div_of_nonneg_left hC (div_pos hθ0 Real.pi_pos) h1).trans_eq ?_
      field_simp [hθ0.ne', Real.pi_pos.ne']
    have hcont_g : ContinuousOn (fun θ : ℝ => C * Real.pi * (2 * Real.pi - θ)⁻¹)
        (Set.Icc Real.pi (2 * Real.pi - δ)) := by
      intro θ hθ
      have hθ0 : 2 * Real.pi - θ ≠ 0 := by linarith [hθ.2]
      fun_prop (disch := assumption)
    have hftc : ∫ θ in Real.pi..(2 * Real.pi - δ), (C * Real.pi * (2 * Real.pi - θ)⁻¹) =
        (-C * Real.pi * Real.log δ) - (-C * Real.pi * Real.log Real.pi) := by
      have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => -C * Real.pi * Real.log (2 * Real.pi - θ)) (fun θ hθ => by
        have hθ_mem : θ ∈ Set.Icc Real.pi (2 * Real.pi - δ) := by rwa [Set.uIcc_of_le hsub_le] at hθ
        have hθ0 : 2 * Real.pi - θ ≠ 0 := by linarith [hθ_mem.2]
        have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi - x) (-1) θ := by
          simpa using (hasDerivAt_id θ).const_sub (2 * Real.pi)
        have hd := ((Real.hasDerivAt_log hθ0).comp θ hlin).const_mul (-C * Real.pi)
        have hval : -C * Real.pi * ((2 * Real.pi - θ)⁻¹ * -1) = C * Real.pi * (2 * Real.pi - θ)⁻¹ := by
          ring
        rwa [hval] at hd) (hcont_g.intervalIntegrable_of_Icc hsub_le)
      simpa [show 2 * Real.pi - (2 * Real.pi - δ) = δ by ring,
        show 2 * Real.pi - Real.pi = Real.pi by ring] using hraw
    calc ∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ θ in Real.pi..(2 * Real.pi - δ), (C * Real.pi * (2 * Real.pi - θ)⁻¹) :=
          intervalIntegral.integral_mono_on hsub_le
            (hint_all _ _ Real.pi_pos.le hsub_le (by linarith))
            (hcont_g.intervalIntegrable_of_Icc hsub_le) hle
      _ = C * Real.pi * (Real.log Real.pi - Real.log δ) := by rw [hftc]; ring
      _ = C * Real.pi * Real.log (Real.pi * ((m : ℝ) + 2)) := by
          rw [← Real.log_div Real.pi_pos.ne' hδ_pos.ne']
          simp [δ, div_inv_eq_mul]
  have hsplit :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ =
        (∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 0 δ le_rfl hδ_pos.le (by linarith))
      (hint_all δ (2 * Real.pi) hδ_pos.le (by linarith) le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all δ Real.pi hδ_pos.le hδ_lt_pi.le (by linarith))
      (hint_all Real.pi (2 * Real.pi) Real.pi_pos.le (by linarith) le_rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all Real.pi (2 * Real.pi - δ) Real.pi_pos.le (by linarith) (by linarith))
      (hint_all (2 * Real.pi - δ) (2 * Real.pi) (by linarith) (by linarith) le_rfl)
    linarith
  have htot : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤
      C * (1 / Real.pi + Real.log (Real.pi * ((m : ℝ) + 2))) := by
    rw [hsplit]
    have hsum : (∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖) ≤
        2 * C + 2 * (C * Real.pi * Real.log (Real.pi * ((m : ℝ) + 2))) := by linarith
    have hinv_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    calc (2 * Real.pi)⁻¹ * _
        ≤ (2 * Real.pi)⁻¹ * (2 * C + 2 * (C * Real.pi * Real.log (Real.pi * ((m : ℝ) + 2)))) := by
          gcongr
      _ = C * (1 / Real.pi + Real.log (Real.pi * ((m : ℝ) + 2))) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hpi]
  have hratio : r ^ m = (1 / s) ^ m * ρ ^ m := by
    have hs_ne : s ≠ 0 := by linarith
    simp only [ρ]
    rw [mul_pow, ← mul_assoc, mul_comm ((1 / s) ^ m) (r ^ m), mul_assoc, ← mul_pow,
      one_div_mul_cancel hs_ne, one_pow, mul_one]
  have h1s : (1 / s) ^ m ≤ Real.exp 1 := by
    have : 1 / s = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by simp only [s]; rw [one_div_div]
    rw [this]; exact one_add_inv_pow_le_exp m
  rw [hratio]
  calc ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ((1 / s) ^ m * ρ ^ m)
      = (1 / s) ^ m * (‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ρ ^ m) := by ring
    _ ≤ Real.exp 1 * (C * (1 / Real.pi + Real.log (Real.pi * ((m : ℝ) + 2)))) := by
        have h1 : 0 ≤ ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ρ ^ m := by positivity
        have h2 : 0 ≤ (1 / s) ^ m := by positivity
        have h3 := hcauchy.trans htot
        nlinarith [Real.exp_pos 1]
    _ = Real.exp 1 * C * (1 / Real.pi + Real.log (Real.pi * ((m : ℝ) + 2))) := by ring

/-- Circle bound (Version C, integer `p ≥ 2`): `‖f x‖ ≤ C / ‖1 - x/r‖^p` gives `O((m + 2)^(p - 1))`. -/
private lemma circle_coeff_bound_pow {f : ℂ → ℂ} {r C : ℝ} {p : ℕ} (hr : 0 < r) (hC : 0 ≤ C)
    (hp : 2 ≤ p)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hb : ∀ x ∈ Metric.ball (0 : ℂ) r, ‖f x‖ ≤ C / ‖1 - x / (r : ℂ)‖ ^ p) :
    ∀ m : ℕ, ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * r ^ m ≤
      Real.exp 1 * C * (1 / Real.pi + Real.pi ^ (p - 1)) * ((m : ℝ) + 2) ^ (p - 1) := by
  intro m
  set s : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2)
  set ρ : ℝ := r * s
  have hs0 : (1 / 2 : ℝ) ≤ s := by
    simp only [s]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hs1 : s < 1 := by
    simp only [s]; rw [div_lt_one (by positivity)]; linarith
  have hρ_pos : 0 < ρ := mul_pos hr (by linarith)
  have hρ_lt : ρ < r := by nlinarith
  have hcl : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hρ_lt
  have hcauchy := cauchy_taylor_norm_le hρ_pos (hf.mono hcl) m
  set δ : ℝ := 1 / ((m : ℝ) + 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_pi : δ < Real.pi := by
    have h1 : δ ≤ 1 / 2 := by simp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.two_le_pi]
  have h1ms : 1 - s = δ := by
    simp only [s, δ]; have : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [this]; ring
  have hcont_f : ContinuousOn (fun θ : ℝ => ‖f (circleMap 0 ρ θ)‖) (Set.Icc 0 (2 * Real.pi)) := by
    have hc := (hf.mono hcl).continuousOn
    refine ContinuousOn.norm (hc.comp (continuous_circleMap 0 ρ).continuousOn fun θ _ => ?_)
    simp [Metric.mem_closedBall, dist_zero_right, circleMap, abs_of_pos hρ_pos]
  have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      IntervalIntegrable (fun θ => ‖f (circleMap 0 ρ θ)‖) volume a b := by
    intro a b ha hab hb'
    exact (hcont_f.mono (Set.Icc_subset_Icc ha hb')).intervalIntegrable_of_Icc hab
  have hpt : ∀ θ : ℝ, ‖f (circleMap 0 ρ θ)‖ ≤
      C / ‖(1 : ℂ) - (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ p := by
    intro θ
    have hmem : circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) r := by
      simp [Metric.mem_ball, dist_zero_right, circleMap, abs_of_pos hρ_pos, hρ_lt]
    have hdiv : circleMap 0 ρ θ / (r : ℂ) = (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [circleMap, zero_add, ρ]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      push_cast; field_simp [hrC]
    simpa [hdiv] using hb _ hmem
  have hp_eq : p = (p - 1) + 1 := by omega
  have hpm1 : 1 ≤ p - 1 := by omega
  have hδ_pow : δ * (C / δ ^ p) = C * ((m : ℝ) + 2) ^ (p - 1) := by
    have h1 : δ ^ p = δ ^ (p - 1) * δ := by conv_lhs => rw [hp_eq]; rw [pow_succ]
    rw [h1]
    have hδp : δ ^ (p - 1) ≠ 0 := pow_ne_zero _ hδ_pos.ne'
    have h2 : δ * (C / (δ ^ (p - 1) * δ)) = C / δ ^ (p - 1) := by
      field_simp [hδ_pos.ne', hδp]
    rw [h2]; simp only [δ, one_div, inv_pow, div_inv_eq_mul]
  have hint1 : ∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖ ≤ C * ((m : ℝ) + 2) ^ (p - 1) := by
    have hle : ∀ θ ∈ Set.Icc (0 : ℝ) δ, ‖f (circleMap 0 ρ θ)‖ ≤ C / δ ^ p := by
      intro θ _
      refine (hpt θ).trans (div_le_div_of_nonneg_left hC (pow_pos hδ_pos p) ?_)
      apply pow_le_pow_left₀ hδ_pos.le
      rw [← h1ms]; exact norm_one_sub_mul_exp_ge_sub (by linarith) hs1.le
    calc ∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ _ in (0 : ℝ)..δ, (C / δ ^ p) :=
          intervalIntegral.integral_mono_on hδ_pos.le (hint_all 0 δ le_rfl hδ_pos.le (by linarith))
            intervalIntegrable_const hle
      _ = δ * (C / δ ^ p) := by simp [smul_eq_mul]; ring
      _ = C * ((m : ℝ) + 2) ^ (p - 1) := hδ_pow
  have hint4 : ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤
      C * ((m : ℝ) + 2) ^ (p - 1) := by
    have hle : ∀ θ ∈ Set.Icc (2 * Real.pi - δ) (2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤ C / δ ^ p := by
      intro θ _
      refine (hpt θ).trans (div_le_div_of_nonneg_left hC (pow_pos hδ_pos p) ?_)
      apply pow_le_pow_left₀ hδ_pos.le
      rw [← h1ms]; exact norm_one_sub_mul_exp_ge_sub (by linarith) hs1.le
    calc ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ _ in (2 * Real.pi - δ)..(2 * Real.pi), (C / δ ^ p) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hint_all _ _ (by linarith) (by linarith) le_rfl) intervalIntegrable_const hle
      _ = δ * (C / δ ^ p) := by simp [smul_eq_mul]; ring
      _ = C * ((m : ℝ) + 2) ^ (p - 1) := hδ_pow
  have hpm1_ge1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hpm1
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith
  have hint2 : ∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖ ≤
      C * Real.pi ^ p * ((m : ℝ) + 2) ^ (p - 1) := by
    have hle : ∀ θ ∈ Set.Icc δ Real.pi, ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.pi ^ p / θ ^ p := by
      intro θ hθ
      have hθ0 : 0 < θ := lt_of_lt_of_le hδ_pos hθ.1
      refine (hpt θ).trans ?_
      have h1 := pow_le_pow_left₀ (div_nonneg hθ0.le Real.pi_pos.le)
        (norm_one_sub_mul_exp_ge_theta hs0 hθ0.le hθ.2) p
      refine (div_le_div_of_nonneg_left hC (pow_pos (div_pos hθ0 Real.pi_pos) p) h1).trans_eq ?_
      rw [div_pow, div_div_eq_mul_div]
    have hcont_g : ContinuousOn (fun θ : ℝ => C * Real.pi ^ p / θ ^ p) (Set.Icc δ Real.pi) := by
      intro θ hθ
      have hθ0 : θ ^ p ≠ 0 := pow_ne_zero p (lt_of_lt_of_le hδ_pos hθ.1).ne'
      fun_prop (disch := assumption)
    have hftc : ∫ θ in δ..Real.pi, (C * Real.pi ^ p / θ ^ p) =
        (-(C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * Real.pi ^ (p - 1)))) -
        (-(C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * δ ^ (p - 1)))) := by
      have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => -(C * Real.pi ^ p) * (((p - 1 : ℕ) : ℝ) * θ ^ (p - 1))⁻¹)
        (fun θ hθ => by
        have hθ_mem : θ ∈ Set.Icc δ Real.pi := by rwa [Set.uIcc_of_le hδ_lt_pi.le] at hθ
        have hθ0 : θ ≠ 0 := (lt_of_lt_of_le hδ_pos hθ_mem.1).ne'
        have hd1 : HasDerivAt (fun x : ℝ => x ^ (p - 1)) (((p - 1 : ℕ) : ℝ) * θ ^ (p - 2)) θ := by
          have h0 := hasDerivAt_pow (p - 1) θ
          have hsub : p - 1 - 1 = p - 2 := by omega
          rwa [hsub] at h0
        have hd2 := ((hd1.const_mul ((p - 1 : ℕ) : ℝ)).inv
          (mul_ne_zero hpm1_pos.ne' (pow_ne_zero _ hθ0))).const_mul (-(C * Real.pi ^ p))
        have hval : -(C * Real.pi ^ p) * (-(((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * θ ^ (p - 2))) /
            (((p - 1 : ℕ) : ℝ) * θ ^ (p - 1)) ^ 2) = C * Real.pi ^ p / θ ^ p := by
          have hθp : θ ^ (p - 1) ≠ 0 := pow_ne_zero _ hθ0
          have hθpp : θ ^ p ≠ 0 := pow_ne_zero _ hθ0
          have hpow : θ ^ (p - 2) / (θ ^ (p - 1)) ^ 2 = 1 / θ ^ p := by
            rw [div_eq_div_iff (pow_ne_zero _ hθp) hθpp, one_mul, ← pow_mul, ← pow_add]
            congr 1; omega
          calc -(C * Real.pi ^ p) * (-(((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * θ ^ (p - 2))) /
                  (((p - 1 : ℕ) : ℝ) * θ ^ (p - 1)) ^ 2)
              = C * Real.pi ^ p * ((((p - 1 : ℕ) : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) ^ 2) *
                  (θ ^ (p - 2) / (θ ^ (p - 1)) ^ 2)) := by ring
            _ = C * Real.pi ^ p * (1 * (1 / θ ^ p)) := by
                  rw [div_self (pow_ne_zero 2 hpm1_pos.ne'), hpow]
            _ = C * Real.pi ^ p / θ ^ p := by ring
        rwa [hval] at hd2) (hcont_g.intervalIntegrable_of_Icc hδ_lt_pi.le)
      simpa [div_eq_mul_inv] using hraw
    calc ∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ θ in δ..Real.pi, (C * Real.pi ^ p / θ ^ p) :=
          intervalIntegral.integral_mono_on hδ_lt_pi.le
            (hint_all _ _ hδ_pos.le hδ_lt_pi.le (by linarith))
            (hcont_g.intervalIntegrable_of_Icc hδ_lt_pi.le) hle
      _ = C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * δ ^ (p - 1)) -
            C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * Real.pi ^ (p - 1)) := by rw [hftc]; ring
      _ ≤ C * Real.pi ^ p / (1 * δ ^ (p - 1)) := by
          have hsub0 : 0 ≤ C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * Real.pi ^ (p - 1)) := by positivity
          have hden : 1 * δ ^ (p - 1) ≤ ((p - 1 : ℕ) : ℝ) * δ ^ (p - 1) := by gcongr
          linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ C * Real.pi ^ p)
            (by positivity : 0 < 1 * δ ^ (p - 1)) hden]
      _ = C * Real.pi ^ p * ((m : ℝ) + 2) ^ (p - 1) := by
          simp only [one_mul, δ, one_div, inv_pow, div_inv_eq_mul]
  have hint3 : ∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖ ≤
      C * Real.pi ^ p * ((m : ℝ) + 2) ^ (p - 1) := by
    have hsub_le : Real.pi ≤ 2 * Real.pi - δ := by linarith
    have hle : ∀ θ ∈ Set.Icc Real.pi (2 * Real.pi - δ),
        ‖f (circleMap 0 ρ θ)‖ ≤ C * Real.pi ^ p / (2 * Real.pi - θ) ^ p := by
      intro θ hθ
      have hθ0 : 0 < 2 * Real.pi - θ := by linarith [hθ.2]
      refine (hpt θ).trans ?_
      have h1 := pow_le_pow_left₀ (div_nonneg hθ0.le Real.pi_pos.le)
        (norm_one_sub_mul_exp_ge_two_pi_sub hs0 hθ.1 (by linarith [hθ.2])) p
      refine (div_le_div_of_nonneg_left hC (pow_pos (div_pos hθ0 Real.pi_pos) p) h1).trans_eq ?_
      rw [div_pow, div_div_eq_mul_div]
    have hcont_g : ContinuousOn (fun θ : ℝ => C * Real.pi ^ p / (2 * Real.pi - θ) ^ p)
        (Set.Icc Real.pi (2 * Real.pi - δ)) := by
      intro θ hθ
      have hθ0 : (2 * Real.pi - θ) ^ p ≠ 0 := pow_ne_zero p (by linarith [hθ.2])
      fun_prop (disch := assumption)
    have hftc : ∫ θ in Real.pi..(2 * Real.pi - δ), (C * Real.pi ^ p / (2 * Real.pi - θ) ^ p) =
        (C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * δ ^ (p - 1))) -
        (C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * Real.pi ^ (p - 1))) := by
      have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => (C * Real.pi ^ p) * (((p - 1 : ℕ) : ℝ) * (2 * Real.pi - θ) ^ (p - 1))⁻¹)
        (fun θ hθ => by
        have hθ_mem : θ ∈ Set.Icc Real.pi (2 * Real.pi - δ) := by rwa [Set.uIcc_of_le hsub_le] at hθ
        have hθ0 : 2 * Real.pi - θ ≠ 0 := by linarith [hθ_mem.2]
        have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi - x) (-1) θ := by
          simpa using (hasDerivAt_id θ).const_sub (2 * Real.pi)
        have hd1 : HasDerivAt (fun x : ℝ => (2 * Real.pi - x) ^ (p - 1))
            (((p - 1 : ℕ) : ℝ) * (2 * Real.pi - θ) ^ (p - 2) * (-1)) θ := by
          have h0 := (hasDerivAt_pow (p - 1) (2 * Real.pi - θ)).comp θ hlin
          have hsub : p - 1 - 1 = p - 2 := by omega
          rwa [hsub] at h0
        have hd2 := ((hd1.const_mul ((p - 1 : ℕ) : ℝ)).inv
          (mul_ne_zero hpm1_pos.ne' (pow_ne_zero _ hθ0))).const_mul (C * Real.pi ^ p)
        have hval : C * Real.pi ^ p *
            (-(((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * (2 * Real.pi - θ) ^ (p - 2) * -1)) /
              (((p - 1 : ℕ) : ℝ) * (2 * Real.pi - θ) ^ (p - 1)) ^ 2) =
            C * Real.pi ^ p / (2 * Real.pi - θ) ^ p := by
          have hθp : (2 * Real.pi - θ) ^ (p - 1) ≠ 0 := pow_ne_zero _ hθ0
          have hθpp : (2 * Real.pi - θ) ^ p ≠ 0 := pow_ne_zero _ hθ0
          have hpow : (2 * Real.pi - θ) ^ (p - 2) / ((2 * Real.pi - θ) ^ (p - 1)) ^ 2 =
              1 / (2 * Real.pi - θ) ^ p := by
            rw [div_eq_div_iff (pow_ne_zero _ hθp) hθpp, one_mul, ← pow_mul, ← pow_add]
            congr 1; omega
          calc C * Real.pi ^ p *
                (-(((p - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * (2 * Real.pi - θ) ^ (p - 2) * -1)) /
                  (((p - 1 : ℕ) : ℝ) * (2 * Real.pi - θ) ^ (p - 1)) ^ 2)
              = C * Real.pi ^ p * ((((p - 1 : ℕ) : ℝ) ^ 2 / ((p - 1 : ℕ) : ℝ) ^ 2) *
                  ((2 * Real.pi - θ) ^ (p - 2) / ((2 * Real.pi - θ) ^ (p - 1)) ^ 2)) := by ring
            _ = C * Real.pi ^ p * (1 * (1 / (2 * Real.pi - θ) ^ p)) := by
                  rw [div_self (pow_ne_zero 2 hpm1_pos.ne'), hpow]
            _ = C * Real.pi ^ p / (2 * Real.pi - θ) ^ p := by ring
        rwa [hval] at hd2) (hcont_g.intervalIntegrable_of_Icc hsub_le)
      simpa [div_eq_mul_inv, show 2 * Real.pi - (2 * Real.pi - δ) = δ by ring,
        show 2 * Real.pi - Real.pi = Real.pi by ring] using hraw
    calc ∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖
        ≤ ∫ θ in Real.pi..(2 * Real.pi - δ), (C * Real.pi ^ p / (2 * Real.pi - θ) ^ p) :=
          intervalIntegral.integral_mono_on hsub_le
            (hint_all _ _ Real.pi_pos.le hsub_le (by linarith))
            (hcont_g.intervalIntegrable_of_Icc hsub_le) hle
      _ = C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * δ ^ (p - 1)) -
            C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * Real.pi ^ (p - 1)) := by rw [hftc]
      _ ≤ C * Real.pi ^ p / (1 * δ ^ (p - 1)) := by
          have hsub0 : 0 ≤ C * Real.pi ^ p / (((p - 1 : ℕ) : ℝ) * Real.pi ^ (p - 1)) := by positivity
          have hden : 1 * δ ^ (p - 1) ≤ ((p - 1 : ℕ) : ℝ) * δ ^ (p - 1) := by gcongr
          linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ C * Real.pi ^ p)
            (by positivity : 0 < 1 * δ ^ (p - 1)) hden]
      _ = C * Real.pi ^ p * ((m : ℝ) + 2) ^ (p - 1) := by
          simp only [one_mul, δ, one_div, inv_pow, div_inv_eq_mul]
  have hsplit :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ =
        (∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all 0 δ le_rfl hδ_pos.le (by linarith))
      (hint_all δ (2 * Real.pi) hδ_pos.le (by linarith) le_rfl)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all δ Real.pi hδ_pos.le hδ_lt_pi.le (by linarith))
      (hint_all Real.pi (2 * Real.pi) Real.pi_pos.le (by linarith) le_rfl)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hint_all Real.pi (2 * Real.pi - δ) Real.pi_pos.le (by linarith) (by linarith))
      (hint_all (2 * Real.pi - δ) (2 * Real.pi) (by linarith) (by linarith) le_rfl)
    linarith
  have htot : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖ ≤
      C * (1 / Real.pi + Real.pi ^ (p - 1)) * ((m : ℝ) + 2) ^ (p - 1) := by
    rw [hsplit]
    have hsum : (∫ θ in (0 : ℝ)..δ, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in δ..Real.pi, ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in Real.pi..(2 * Real.pi - δ), ‖f (circleMap 0 ρ θ)‖) +
        (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖f (circleMap 0 ρ θ)‖) ≤
        2 * (C * ((m : ℝ) + 2) ^ (p - 1)) +
        2 * (C * Real.pi ^ p * ((m : ℝ) + 2) ^ (p - 1)) := by linarith
    have hinv_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
    calc (2 * Real.pi)⁻¹ * _
        ≤ (2 * Real.pi)⁻¹ * (2 * (C * ((m : ℝ) + 2) ^ (p - 1)) +
            2 * (C * Real.pi ^ p * ((m : ℝ) + 2) ^ (p - 1))) := by gcongr
      _ = C * (1 / Real.pi + Real.pi ^ (p - 1)) * ((m : ℝ) + 2) ^ (p - 1) := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hpip : Real.pi ^ p = Real.pi ^ (p - 1) * Real.pi := by
            conv_lhs => rw [hp_eq, pow_succ]
          rw [hpip]
          field_simp [hpi]
  have hratio : r ^ m = (1 / s) ^ m * ρ ^ m := by
    have hs_ne : s ≠ 0 := by linarith
    simp only [ρ]
    rw [mul_pow, ← mul_assoc, mul_comm ((1 / s) ^ m) (r ^ m), mul_assoc, ← mul_pow,
      one_div_mul_cancel hs_ne, one_pow, mul_one]
  have h1s : (1 / s) ^ m ≤ Real.exp 1 := by
    have : 1 / s = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by simp only [s]; rw [one_div_div]
    rw [this]; exact one_add_inv_pow_le_exp m
  rw [hratio]
  calc ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ((1 / s) ^ m * ρ ^ m)
      = (1 / s) ^ m * (‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ρ ^ m) := by ring
    _ ≤ Real.exp 1 * (C * (1 / Real.pi + Real.pi ^ (p - 1)) * ((m : ℝ) + 2) ^ (p - 1)) := by
        have h1 : 0 ≤ ‖iteratedDeriv m f 0 / (m.factorial : ℂ)‖ * ρ ^ m := by positivity
        have h2 : 0 ≤ (1 / s) ^ m := by positivity
        have h3 := hcauchy.trans htot
        nlinarith [Real.exp_pos 1]
    _ = Real.exp 1 * C * (1 / Real.pi + Real.pi ^ (p - 1)) * ((m : ℝ) + 2) ^ (p - 1) := by ring

/-- Remainder bound for every `k : ℕ`: `r^n * [x^n] E_k(x) / n^(k - 3/2) → 0`. -/
private lemma remainder_tendsto_zero {r : ℝ} (hr_lo : 2575 / 10000 ≤ r) (hr_hi : r ≤ 2576 / 10000)
    (hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0)
    (k : ℕ) :
    let E : ℂ → ℂ :=
      if k = 0 then fun x => Yk r 0 x - (-(BReal r) : ℂ) * tFun r x
      else fun x => Yk r k x - (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1)
    Tendsto (fun n : ℕ =>
        ‖iteratedDeriv n E 0 / (n.factorial : ℂ)‖ * r ^ n / (n : ℝ) ^ ((k : ℝ) - 3 / 2))
      atTop (𝓝 0) := by
  intro E
  have hr0 : 0 < r := by linarith
  have hrR : r < R0 := by norm_num [R0]; linarith
  have hball_sub : Metric.ball (0 : ℂ) r ⊆ slitDisk r := ball_r_subset_slitDisk hr0 hrR
  have hK_compact : IsCompact (Metric.closedBall (0 : ℂ) r \ Metric.ball (r : ℂ) ρ0) :=
    (isCompact_closedBall (0 : ℂ) r).diff Metric.isOpen_ball
  have hK_sub : Metric.closedBall (0 : ℂ) r \ Metric.ball (r : ℂ) ρ0 ⊆ slitDisk r := by
    intro x hx
    have hx1 : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx2 : x ≠ (r : ℂ) := by
      intro heq; subst heq; exact hx.2 (Metric.mem_ball_self (by norm_num [ρ0]))
    refine ⟨hx1.trans_lt hrR, ?_⟩
    by_contra hnot
    rw [Complex.mem_slitPlane_iff] at hnot
    push Not at hnot
    have him : (1 - x / (r : ℂ)).im = 0 := hnot.2
    have hre : (1 - x / (r : ℂ)).re ≤ 0 := hnot.1
    have hxim : x.im = 0 := by
      simp only [Complex.sub_im, Complex.one_im, Complex.div_ofReal_im] at him
      have := div_eq_zero_iff.mp (by linarith : x.im / r = 0)
      exact this.resolve_right hr0.ne'
    have hxre : r ≤ x.re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re] at hre
      have hre' : 1 ≤ x.re / r := by linarith
      rw [le_div_iff₀ hr0] at hre'; linarith
    have hxre_le : x.re ≤ r := (Complex.re_le_norm x).trans hx1
    exact hx2 (Complex.ext (by simp; linarith) (by simp [hxim]))
  have hcl_sub : Metric.closedBall (r : ℂ) ρ0 ⊆ Metric.ball (r : ℂ) ρ1 :=
    Metric.closedBall_subset_ball (by norm_num [ρ0, ρ1])
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have ht_norm_sq : ∀ x ∈ Metric.ball (0 : ℂ) r, ‖tFun r x‖ ^ 2 = ‖1 - x / (r : ℂ)‖ := by
    intro x hx
    have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (hball_sub hx).2
    rw [← norm_pow, tFun_sq h1m]
  have ht_norm : ∀ x ∈ Metric.ball (0 : ℂ) r, ‖tFun r x‖ = Real.sqrt ‖1 - x / (r : ℂ)‖ := by
    intro x hx
    rw [← ht_norm_sq x hx, Real.sqrt_sq (norm_nonneg _)]
  have h1m_le2 : ∀ x ∈ Metric.ball (0 : ℂ) r, ‖1 - x / (r : ℂ)‖ ≤ 2 := by
    intro x hx
    have hxr : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
    calc ‖1 - x / (r : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖x / (r : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖x‖ / r := by simp [Complex.norm_real, abs_of_pos hr0]
      _ ≤ 1 + 1 := by gcongr; rw [div_le_one hr0]; exact hxr.le
      _ = 2 := by norm_num
  have hE_diff : DifferentiableOn ℂ E (slitDisk r) := by
    dsimp only [E]
    split_ifs
    · exact (Yk_differentiableOn hr_lo hr_hi hQ 0).sub ((tFun_differentiableOn r).const_mul _)
    · exact (Yk_differentiableOn hr_lo hr_hi hQ k).sub
        (((tFun_differentiableOn r).inv (fun x _ => tFun_ne_zero r x)).pow _ |>.const_mul _)
  -- Split into `k = 0`, `k = 1`, `k = 2`, `k ≥ 3`
  match hk : k with
  | 0 =>
    -- Use `E''` with `circle_coeff_bound_sqrt`!
    have hE_eq : E = fun x => Yk r 0 x - (-(BReal r) : ℂ) * tFun r x := by
      dsimp only [E]; rw [hk, if_pos rfl]
    -- On `B(r, ρ1)`, define holomorphic `h0 x := (g0Fun r x - (-BReal r)) / (1 - x/r)`
    have hPG0 := PGPair_differentiableOn hr_lo hr_hi hQ 0
    have hf0_diff : DifferentiableOn ℂ (f0Fun r) (Metric.ball (r : ℂ) ρ1) := by
      simpa [PGPair_zero] using hPG0.1
    have hg0_diff : DifferentiableOn ℂ (g0Fun r) (Metric.ball (r : ℂ) ρ1) := by
      simpa [PGPair_zero] using hPG0.2
    have hg0_r : g0Fun r (r : ℂ) = (-(BReal r) : ℂ) := (real_constants_props hr_lo hr_hi hQ).2.1
    let h0 : ℂ → ℂ := Function.update
      (fun z => (g0Fun r z - g0Fun r (r : ℂ)) / (1 - z / (r : ℂ))) (r : ℂ)
      (-(r : ℂ) * deriv (g0Fun r) (r : ℂ))
    have hh0_diff : DifferentiableOn ℂ h0 (Metric.ball (r : ℂ) ρ1) := by
      have hr_mem : (r : ℂ) ∈ Metric.ball (r : ℂ) ρ1 := Metric.mem_ball_self (by norm_num [ρ1])
      have hg_at : DifferentiableAt ℂ (g0Fun r) (r : ℂ) :=
        hg0_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hr_mem)
      have hlim : Tendsto (fun z => (g0Fun r z - g0Fun r (r : ℂ)) / (1 - z / (r : ℂ)))
          (𝓝[≠] (r : ℂ)) (𝓝 (-(r : ℂ) * deriv (g0Fun r) (r : ℂ))) := by
        have hderiv : Tendsto (fun z => (g0Fun r z - g0Fun r (r : ℂ)) / (z - (r : ℂ)))
            (𝓝[≠] (r : ℂ)) (𝓝 (deriv (g0Fun r) (r : ℂ))) :=
          hg_at.hasDerivAt.tendsto_slope.congr fun z => by simp [slope_def_field]
        refine (hderiv.const_mul (-(r : ℂ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hzr : z ≠ (r : ℂ) := hz
        have hsub : z - (r : ℂ) ≠ 0 := sub_ne_zero.mpr hzr
        have h1m : 1 - z / (r : ℂ) ≠ 0 := by
          intro h; exact hzr (by have := sub_eq_zero.mp h; rw [eq_div_iff hrc0] at this; simpa using this.symm)
        field_simp [hrc0, hsub, h1m]; ring
      have hdiff_p : DifferentiableOn ℂ
          (fun z => (g0Fun r z - g0Fun r (r : ℂ)) / (1 - z / (r : ℂ)))
          (Metric.ball (r : ℂ) ρ1 \ {(r : ℂ)}) := by
        intro z hz
        have hzr : z ≠ (r : ℂ) := by simpa using hz.2
        have h1m : 1 - z / (r : ℂ) ≠ 0 := by
          intro h; exact hzr (by have := sub_eq_zero.mp h; rw [eq_div_iff hrc0] at this; simpa using this.symm)
        have hnum : DifferentiableWithinAt ℂ (fun w => g0Fun r w - g0Fun r (r : ℂ))
            (Metric.ball (r : ℂ) ρ1 \ {(r : ℂ)}) z :=
          ((hg0_diff z hz.1).sub (differentiableWithinAt_const _)).mono Set.sdiff_subset
        exact hnum.div (by fun_prop) h1m
      have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO
        (Metric.isOpen_ball.mem_nhds hr_mem) hdiff_p (by
          have hsub_t : Tendsto (fun z : ℂ => z - (r : ℂ)) (𝓝[≠] (r : ℂ)) (𝓝 0) := by
            have hc : ContinuousAt (fun z : ℂ => z - (r : ℂ)) (r : ℂ) := by fun_prop
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          have h1 := hsub_t.mul hlim
          rw [zero_mul] at h1
          rw [Asymptotics.isLittleO_iff_tendsto' (by
            filter_upwards [self_mem_nhdsWithin] with z hz h0'
            exfalso; exact inv_ne_zero (sub_ne_zero.mpr hz) h0')]
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          rw [div_inv_eq_mul, mul_comm]; simp [div_self hrc0])
      rw [hlim.limUnder_eq] at hrem; exact hrem
    -- Compute `E'' x` on `B(r, ρ1) ∩ slitDisk r`:
    -- `E x = f0Fun r x + h0 x * (tFun r x)^3`
    have hE_near : ∀ x ∈ Metric.ball (r : ℂ) ρ1 ∩ slitDisk r,
        E x = f0Fun r x + h0 x * tFun r x ^ 3 := by
      intro x hx
      have hxr : x ≠ (r : ℂ) := slitDisk_ne_r hr0 hx.2
      have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hx.2.2
      have hp := pEval_PGPair hr_lo hr_hi hQ 0 x hx
      rw [PGPair_zero, expT, pow_zero, one_mul, pEval] at hp
      dsimp only at hp
      rw [hE_eq]; dsimp only
      rw [← hp, ← hg0_r]
      have hh0_eq : h0 x = (g0Fun r x - g0Fun r (r : ℂ)) / (1 - x / (r : ℂ)) :=
        Function.update_of_ne hxr _ _
      rw [hh0_eq, pow_succ', tFun_sq h1m]
      field_simp [h1m]; ring
    -- Hence `deriv (deriv E)` on `B(r, ρ1) ∩ slitDisk r` is bounded by `C / ‖tFun r x‖`
    have hE2_diff : DifferentiableOn ℂ (deriv (deriv E)) (slitDisk r) :=
      (hE_diff.deriv (isOpen_slitDisk r)).deriv (isOpen_slitDisk r)
    have hE2_near : ∀ x ∈ Metric.ball (r : ℂ) ρ1 ∩ slitDisk r,
        deriv (deriv E) x =
          deriv (deriv (f0Fun r)) x +
          deriv (deriv h0) x * tFun r x ^ 3 -
          (3 / (r : ℂ)) * deriv h0 x * tFun r x +
          (3 / (4 * (r : ℂ) ^ 2)) * h0 x / tFun r x := by
      intro x hx
      have hopen : IsOpen (Metric.ball (r : ℂ) ρ1 ∩ slitDisk r) :=
        Metric.isOpen_ball.inter (isOpen_slitDisk r)
      have hmem_nhds := hopen.mem_nhds hx
      have hd1_eq : ∀ y ∈ Metric.ball (r : ℂ) ρ1 ∩ slitDisk r,
          deriv E y = deriv (f0Fun r) y + deriv h0 y * tFun r y ^ 3 -
            (3 / (2 * (r : ℂ))) * h0 y * tFun r y := by
        intro y hy
        have h1m : 1 - y / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hy.2.2
        have ht0 : tFun r y ≠ 0 := tFun_ne_zero r y
        have hEq_ev : E =ᶠ[𝓝 y] (f0Fun r + h0 * (tFun r ^ 3)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => hE_near z hz
        rw [hEq_ev.deriv_eq]
        have hdf0 := (hf0_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hy.1)).hasDerivAt
        have hdh0 := (hh0_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hy.1)).hasDerivAt
        have hdt := deriv_tFun hr0 hy.2
        have hdt3 := hdt.pow 3
        have hsum := hdf0.add (hdh0.mul hdt3)
        rw [hsum.deriv]
        simp only [Pi.pow_apply]
        field_simp [hrc0, ht0]; ring
      have hd1_ev : deriv E =ᶠ[𝓝 x]
          ((deriv (f0Fun r) + deriv h0 * (tFun r ^ 3)) -
            (fun y => (3 / (2 * (r : ℂ))) * h0 y) * tFun r) :=
        Filter.eventually_of_mem hmem_nhds fun y hy => hd1_eq y hy
      rw [hd1_ev.deriv_eq]
      have ht0 : tFun r x ≠ 0 := tFun_ne_zero r x
      have hdf02 := ((hf0_diff.deriv Metric.isOpen_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx.1)).hasDerivAt
      have hdh0 := (hh0_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx.1)).hasDerivAt
      have hdh02 := ((hh0_diff.deriv Metric.isOpen_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx.1)).hasDerivAt
      have hdt := deriv_tFun hr0 hx.2
      have hdt3 := hdt.pow 3
      have h2 := (hdf02.add (hdh02.mul hdt3)).sub
        ((hdh0.const_mul (3 / (2 * (r : ℂ)))).mul hdt)
      rw [h2.deriv]
      simp only [Pi.pow_apply]
      field_simp [hrc0, ht0]; ring
    -- Global bound `‖deriv (deriv E) x‖ ≤ C / √‖1 - x/r‖` on `B(0, r)`
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : ℂ) r,
        ‖deriv (deriv E) x‖ ≤ C / Real.sqrt ‖1 - x / (r : ℂ)‖ := by
      obtain ⟨M1, hM1⟩ := hK_compact.exists_bound_of_continuousOn (hE2_diff.continuousOn.mono hK_sub)
      have hcl_c : IsCompact (Metric.closedBall (r : ℂ) ρ0) := isCompact_closedBall _ _
      obtain ⟨Mf, hMf⟩ := hcl_c.exists_bound_of_continuousOn
        (((hf0_diff.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball).continuousOn.mono hcl_sub)
      obtain ⟨Mh0, hMh0⟩ := hcl_c.exists_bound_of_continuousOn (hh0_diff.continuousOn.mono hcl_sub)
      obtain ⟨Mh1, hMh1⟩ := hcl_c.exists_bound_of_continuousOn
        ((hh0_diff.deriv Metric.isOpen_ball).continuousOn.mono hcl_sub)
      obtain ⟨Mh2, hMh2⟩ := hcl_c.exists_bound_of_continuousOn
        (((hh0_diff.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball).continuousOn.mono hcl_sub)
      set C : ℝ := max (max M1 0 * Real.sqrt 2)
        (max Mf 0 * Real.sqrt 2 + max Mh2 0 * 4 + (3 / r) * max Mh1 0 * 2 +
          (3 / (4 * r ^ 2)) * max Mh0 0)
      refine ⟨C, by positivity, fun x hx => ?_⟩
      have hxs : x ∈ slitDisk r := hball_sub hx
      have h1m_pos : 0 < ‖1 - x / (r : ℂ)‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hxs.2)
      have hsq_pos : 0 < Real.sqrt ‖1 - x / (r : ℂ)‖ := Real.sqrt_pos.mpr h1m_pos
      have hsq_le : Real.sqrt ‖1 - x / (r : ℂ)‖ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (h1m_le2 x hx)
      by_cases hxr : x ∈ Metric.ball (r : ℂ) ρ0
      · have hxc : x ∈ Metric.closedBall (r : ℂ) ρ0 := Metric.ball_subset_closedBall hxr
        rw [hE2_near x ⟨hcl_sub hxc, hxs⟩, le_div_iff₀ hsq_pos, ← ht_norm x hx]
        have ht_le : ‖tFun r x‖ ≤ Real.sqrt 2 := by rw [ht_norm x hx]; exact hsq_le
        have ht_sq_le : ‖tFun r x‖ ^ 2 ≤ 2 := by rw [ht_norm_sq x hx]; exact h1m_le2 x hx
        have ht_4_le : ‖tFun r x‖ ^ 4 ≤ 4 := by nlinarith [norm_nonneg (tFun r x)]
        have hnf := (hMf x hxc).trans (le_max_left Mf 0)
        have hnh0 := (hMh0 x hxc).trans (le_max_left Mh0 0)
        have hnh1 := (hMh1 x hxc).trans (le_max_left Mh1 0)
        have hnh2 := (hMh2 x hxc).trans (le_max_left Mh2 0)
        have ht_pos : 0 < ‖tFun r x‖ := norm_pos_iff.mpr (tFun_ne_zero r x)
        have htri : ‖deriv (deriv (f0Fun r)) x + deriv (deriv h0) x * tFun r x ^ 3 -
            (3 / (r : ℂ)) * deriv h0 x * tFun r x +
            (3 / (4 * (r : ℂ) ^ 2)) * h0 x / tFun r x‖ ≤
            max Mf 0 + max Mh2 0 * ‖tFun r x‖ ^ 3 + (3 / r) * max Mh1 0 * ‖tFun r x‖ +
              (3 / (4 * r ^ 2)) * max Mh0 0 / ‖tFun r x‖ := by
          have h1 : ‖deriv (deriv (f0Fun r)) x + deriv (deriv h0) x * tFun r x ^ 3 -
              (3 / (r : ℂ)) * deriv h0 x * tFun r x +
              (3 / (4 * (r : ℂ) ^ 2)) * h0 x / tFun r x‖ ≤
              ‖deriv (deriv (f0Fun r)) x‖ + ‖deriv (deriv h0) x * tFun r x ^ 3‖ +
              ‖(3 / (r : ℂ)) * deriv h0 x * tFun r x‖ +
              ‖(3 / (4 * (r : ℂ) ^ 2)) * h0 x / tFun r x‖ := by
            calc _ ≤ ‖deriv (deriv (f0Fun r)) x + deriv (deriv h0) x * tFun r x ^ 3 -
                    (3 / (r : ℂ)) * deriv h0 x * tFun r x‖ +
                  ‖(3 / (4 * (r : ℂ) ^ 2)) * h0 x / tFun r x‖ := norm_add_le _ _
              _ ≤ ‖deriv (deriv (f0Fun r)) x + deriv (deriv h0) x * tFun r x ^ 3‖ +
                  ‖(3 / (r : ℂ)) * deriv h0 x * tFun r x‖ +
                  ‖(3 / (4 * (r : ℂ) ^ 2)) * h0 x / tFun r x‖ := by
                  linarith [norm_sub_le (deriv (deriv (f0Fun r)) x + deriv (deriv h0) x * tFun r x ^ 3)
                    ((3 / (r : ℂ)) * deriv h0 x * tFun r x)]
              _ ≤ _ := by
                  linarith [norm_add_le (deriv (deriv (f0Fun r)) x) (deriv (deriv h0) x * tFun r x ^ 3)]
          have ha : ‖deriv (deriv h0) x * tFun r x ^ 3‖ ≤ max Mh2 0 * ‖tFun r x‖ ^ 3 := by
            rw [norm_mul, norm_pow]; gcongr
          have hb' : ‖(3 / (r : ℂ)) * deriv h0 x * tFun r x‖ ≤ (3 / r) * max Mh1 0 * ‖tFun r x‖ := by
            rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
            simp only [Complex.norm_ofNat]; gcongr
          have hc : ‖(3 / (4 * (r : ℂ) ^ 2)) * h0 x / tFun r x‖ ≤
              (3 / (4 * r ^ 2)) * max Mh0 0 / ‖tFun r x‖ := by
            rw [norm_div, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hr0]
            simp only [Complex.norm_ofNat]; gcongr
          linarith
        have hmul := mul_le_mul_of_nonneg_right htri ht_pos.le
        have hsimp : (max Mf 0 + max Mh2 0 * ‖tFun r x‖ ^ 3 + (3 / r) * max Mh1 0 * ‖tFun r x‖ +
            (3 / (4 * r ^ 2)) * max Mh0 0 / ‖tFun r x‖) * ‖tFun r x‖ =
            max Mf 0 * ‖tFun r x‖ + max Mh2 0 * ‖tFun r x‖ ^ 4 +
            (3 / r) * max Mh1 0 * ‖tFun r x‖ ^ 2 + (3 / (4 * r ^ 2)) * max Mh0 0 := by
          field_simp [ht_pos.ne']
        rw [hsimp] at hmul
        refine hmul.trans ?_
        have hC_ge : max Mf 0 * Real.sqrt 2 + max Mh2 0 * 4 + (3 / r) * max Mh1 0 * 2 +
            (3 / (4 * r ^ 2)) * max Mh0 0 ≤ C := le_max_right _ _
        have h1 : max Mf 0 * ‖tFun r x‖ ≤ max Mf 0 * Real.sqrt 2 := by gcongr
        have h2 : max Mh2 0 * ‖tFun r x‖ ^ 4 ≤ max Mh2 0 * 4 := by gcongr
        have h3 : (3 / r) * max Mh1 0 * ‖tFun r x‖ ^ 2 ≤ (3 / r) * max Mh1 0 * 2 := by gcongr
        linarith
      · have hxK : x ∈ Metric.closedBall (0 : ℂ) r \ Metric.ball (r : ℂ) ρ0 :=
          ⟨Metric.ball_subset_closedBall hx, hxr⟩
        rw [le_div_iff₀ hsq_pos]
        have h1 := (hM1 x hxK).trans (le_max_left M1 0)
        have hC_ge : max M1 0 * Real.sqrt 2 ≤ C := le_max_left _ _
        nlinarith [le_max_right M1 0]
    obtain ⟨C, hC, hCb⟩ := hbd
    set B0 : ℝ := Real.exp 1 * C * (1 / Real.pi + 2)
    have hcoeff := circle_coeff_bound_sqrt hr0 hC (hE2_diff.mono hball_sub) hCb
    -- Relate `iteratedDeriv (m + 2) E 0 = iteratedDeriv m (deriv (deriv E)) 0`
    refine squeeze_zero_norm' (a := fun n : ℕ => 2 * B0 * r ^ 2 / Real.sqrt (n : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hid : iteratedDeriv (m + 2) E 0 = iteratedDeriv m (deriv (deriv E)) 0 := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
      rw [Real.norm_of_nonneg (by positivity)]
      have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℝ) * (m + 1 : ℝ)) * (m.factorial : ℝ) := by
        simp [Nat.factorial_succ]; ring
      have h1 : ‖iteratedDeriv (m + 2) E 0 / ((m + 2).factorial : ℂ)‖ * r ^ (m + 2) =
          (‖iteratedDeriv m (deriv (deriv E)) 0 / (m.factorial : ℂ)‖ * r ^ m) *
            (r ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) := by
        rw [hid, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, hfac]
        rw [pow_add]; field_simp
      rw [h1]
      have hpow : ((m + 2 : ℕ) : ℝ) ^ ((0 : ℝ) - 3 / 2) =
          (((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ))⁻¹ := by
        have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [zero_sub, Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      simp only [Nat.cast_zero]
      rw [hpow, div_inv_eq_mul]
      have hcm := hcoeff m
      have hbound : r ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) *
          (((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ)) ≤
          r ^ 2 * 2 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
        --Wait: `(m+2)*sqrt(m+2) / ((m+2)*(m+1)) = sqrt(m+2)/(m+1) ≤ 2/sqrt(m+2)` since `m+2 ≤ 2*(m+1)`!
        have hm2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
        rw [hm2]
        have hpos1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hpos2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hsq : Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) = (m : ℝ) + 2 :=
          Real.mul_self_sqrt hpos1.le
        have hsq_pos : 0 < Real.sqrt ((m : ℝ) + 2) := Real.sqrt_pos.mpr hpos1
        rw [le_div_iff₀ hsq_pos]
        have hcancel : r ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) *
            (((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) * Real.sqrt ((m : ℝ) + 2) =
            r ^ 2 * (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
          calc r ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) *
                  (((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) * Real.sqrt ((m : ℝ) + 2)
              = r ^ 2 * ((m : ℝ) + 2) * (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) /
                  (((m : ℝ) + 2) * ((m : ℝ) + 1)) := by ring
            _ = r ^ 2 * (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
                  rw [hsq]; field_simp [hpos1.ne', hpos2.ne']
        rw [hcancel]
        have : ((m : ℝ) + 2) / ((m : ℝ) + 1) ≤ 2 := by rw [div_le_iff₀ hpos2]; linarith
        nlinarith [sq_nonneg r]
      --Wait: we need `2 * B0 * r ^ 2 / sqrt n`, let's adjust the upper bound `a`!
      have hB0_nonneg : 0 ≤ B0 := by positivity
      calc (‖iteratedDeriv m (deriv (deriv E)) 0 / (m.factorial : ℂ)‖ * r ^ m) *
            (r ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1))) *
            (((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ))
          = (‖iteratedDeriv m (deriv (deriv E)) 0 / (m.factorial : ℂ)‖ * r ^ m) *
            (r ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) *
              (((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ))) := by ring
        _ ≤ B0 * (r ^ 2 * 2 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
            have : 0 ≤ r ^ 2 / (((m : ℝ) + 2) * ((m : ℝ) + 1)) *
                (((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ)) := by positivity
            gcongr
        _ = (2 * B0 * r ^ 2) / Real.sqrt ((m + 2 : ℕ) : ℝ) := by ring
    · -- Wait: `a` was `B0 * r^2 / sqrt n`, so change `a` above to `2 * B0 * r^2 / sqrt n`!
      exact tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  | 1 =>
    -- Use `E'` with `circle_coeff_bound_sqrt`!
    have hE_eq : E = fun x => Yk r 1 x - (PGPair r 1 (r : ℂ)).1 * (tFun r x)⁻¹ := by
      dsimp only [E]; rw [hk, if_neg one_ne_zero]; simp
    have hPG1 := PGPair_differentiableOn hr_lo hr_hi hQ 1
    set F1 := fun x => (PGPair r 1 x).1
    set G1 := fun x => (PGPair r 1 x).2
    let H1 : ℂ → ℂ := Function.update
      (fun z => (F1 z - F1 (r : ℂ)) / (1 - z / (r : ℂ))) (r : ℂ)
      (-(r : ℂ) * deriv F1 (r : ℂ))
    have hH1_diff : DifferentiableOn ℂ H1 (Metric.ball (r : ℂ) ρ1) := by
      have hr_mem : (r : ℂ) ∈ Metric.ball (r : ℂ) ρ1 := Metric.mem_ball_self (by norm_num [ρ1])
      have hF_at : DifferentiableAt ℂ F1 (r : ℂ) :=
        hPG1.1.differentiableAt (Metric.isOpen_ball.mem_nhds hr_mem)
      have hlim : Tendsto (fun z => (F1 z - F1 (r : ℂ)) / (1 - z / (r : ℂ)))
          (𝓝[≠] (r : ℂ)) (𝓝 (-(r : ℂ) * deriv F1 (r : ℂ))) := by
        have hderiv : Tendsto (fun z => (F1 z - F1 (r : ℂ)) / (z - (r : ℂ)))
            (𝓝[≠] (r : ℂ)) (𝓝 (deriv F1 (r : ℂ))) :=
          hF_at.hasDerivAt.tendsto_slope.congr fun z => by simp [slope_def_field]
        refine (hderiv.const_mul (-(r : ℂ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hzr : z ≠ (r : ℂ) := hz
        have hsub : z - (r : ℂ) ≠ 0 := sub_ne_zero.mpr hzr
        have h1m : 1 - z / (r : ℂ) ≠ 0 := by
          intro h; exact hzr (by have := sub_eq_zero.mp h; rw [eq_div_iff hrc0] at this; simpa using this.symm)
        field_simp [hrc0, hsub, h1m]; ring
      have hdiff_p : DifferentiableOn ℂ (fun z => (F1 z - F1 (r : ℂ)) / (1 - z / (r : ℂ)))
          (Metric.ball (r : ℂ) ρ1 \ {(r : ℂ)}) := by
        intro z hz
        have hzr : z ≠ (r : ℂ) := by simpa using hz.2
        have h1m : 1 - z / (r : ℂ) ≠ 0 := by
          intro h; exact hzr (by have := sub_eq_zero.mp h; rw [eq_div_iff hrc0] at this; simpa using this.symm)
        have hnum : DifferentiableWithinAt ℂ (fun w => F1 w - F1 (r : ℂ))
            (Metric.ball (r : ℂ) ρ1 \ {(r : ℂ)}) z :=
          ((hPG1.1 z hz.1).sub (differentiableWithinAt_const _)).mono Set.sdiff_subset
        exact hnum.div (by fun_prop) h1m
      have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO
        (Metric.isOpen_ball.mem_nhds hr_mem) hdiff_p (by
          have hsub_t : Tendsto (fun z : ℂ => z - (r : ℂ)) (𝓝[≠] (r : ℂ)) (𝓝 0) := by
            have hc : ContinuousAt (fun z : ℂ => z - (r : ℂ)) (r : ℂ) := by fun_prop
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          have h1 := hsub_t.mul hlim
          rw [zero_mul] at h1
          rw [Asymptotics.isLittleO_iff_tendsto' (by
            filter_upwards [self_mem_nhdsWithin] with z hz h0'
            exfalso; exact inv_ne_zero (sub_ne_zero.mpr hz) h0')]
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          rw [div_inv_eq_mul, mul_comm]; simp [div_self hrc0])
      rw [hlim.limUnder_eq] at hrem; exact hrem
    have hE_near : ∀ x ∈ Metric.ball (r : ℂ) ρ1 ∩ slitDisk r,
        E x = H1 x * tFun r x + G1 x := by
      intro x hx
      have hxr : x ≠ (r : ℂ) := slitDisk_ne_r hr0 hx.2
      have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hx.2.2
      have ht0 : tFun r x ≠ 0 := tFun_ne_zero r x
      have hp := pEval_PGPair hr_lo hr_hi hQ 1 x hx
      have hexp1 : expT 1 = 1 := rfl
      rw [hexp1, pow_one, pEval] at hp
      rw [hE_eq]; dsimp only
      have hY1 : Yk r 1 x = (F1 x + G1 x * tFun r x) / tFun r x := by
        rw [eq_div_iff ht0]; linear_combination hp.symm
      have hH1_eq : H1 x = (F1 x - F1 (r : ℂ)) / (1 - x / (r : ℂ)) :=
        Function.update_of_ne hxr _ _
      rw [hY1, hH1_eq, ← tFun_sq h1m]
      field_simp [ht0]; ring
    have hE1_diff : DifferentiableOn ℂ (deriv E) (slitDisk r) := hE_diff.deriv (isOpen_slitDisk r)
    have hE1_near : ∀ x ∈ Metric.ball (r : ℂ) ρ1 ∩ slitDisk r,
        deriv E x = deriv H1 x * tFun r x - H1 x / (2 * (r : ℂ) * tFun r x) + deriv G1 x := by
      intro x hx
      have hopen : IsOpen (Metric.ball (r : ℂ) ρ1 ∩ slitDisk r) :=
        Metric.isOpen_ball.inter (isOpen_slitDisk r)
      have hEq_ev : E =ᶠ[𝓝 x] (H1 * tFun r + G1) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => hE_near z hz
      rw [hEq_ev.deriv_eq]
      have hdH := (hH1_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hx.1)).hasDerivAt
      have hdG := (hPG1.2.differentiableAt (Metric.isOpen_ball.mem_nhds hx.1)).hasDerivAt
      have hdt := deriv_tFun hr0 hx.2
      rw [((hdH.mul hdt).add hdG).deriv]
      ring
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : ℂ) r,
        ‖deriv E x‖ ≤ C / Real.sqrt ‖1 - x / (r : ℂ)‖ := by
      obtain ⟨M1, hM1⟩ := hK_compact.exists_bound_of_continuousOn (hE1_diff.continuousOn.mono hK_sub)
      have hcl_c : IsCompact (Metric.closedBall (r : ℂ) ρ0) := isCompact_closedBall _ _
      obtain ⟨MH0, hMH0⟩ := hcl_c.exists_bound_of_continuousOn (hH1_diff.continuousOn.mono hcl_sub)
      obtain ⟨MH1, hMH1⟩ := hcl_c.exists_bound_of_continuousOn
        ((hH1_diff.deriv Metric.isOpen_ball).continuousOn.mono hcl_sub)
      obtain ⟨MG1, hMG1⟩ := hcl_c.exists_bound_of_continuousOn
        ((hPG1.2.deriv Metric.isOpen_ball).continuousOn.mono hcl_sub)
      set C : ℝ := max (max M1 0 * Real.sqrt 2)
        (max MH1 0 * 2 + max MH0 0 / (2 * r) + max MG1 0 * Real.sqrt 2)
      refine ⟨C, by positivity, fun x hx => ?_⟩
      have hxs : x ∈ slitDisk r := hball_sub hx
      have h1m_pos : 0 < ‖1 - x / (r : ℂ)‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hxs.2)
      have hsq_pos : 0 < Real.sqrt ‖1 - x / (r : ℂ)‖ := Real.sqrt_pos.mpr h1m_pos
      have hsq_le : Real.sqrt ‖1 - x / (r : ℂ)‖ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (h1m_le2 x hx)
      by_cases hxr : x ∈ Metric.ball (r : ℂ) ρ0
      · have hxc : x ∈ Metric.closedBall (r : ℂ) ρ0 := Metric.ball_subset_closedBall hxr
        rw [hE1_near x ⟨hcl_sub hxc, hxs⟩, le_div_iff₀ hsq_pos, ← ht_norm x hx]
        have ht_pos : 0 < ‖tFun r x‖ := norm_pos_iff.mpr (tFun_ne_zero r x)
        have ht_le : ‖tFun r x‖ ≤ Real.sqrt 2 := by rw [ht_norm x hx]; exact hsq_le
        have ht_sq_le : ‖tFun r x‖ ^ 2 ≤ 2 := by rw [ht_norm_sq x hx]; exact h1m_le2 x hx
        have hnH0 := (hMH0 x hxc).trans (le_max_left MH0 0)
        have hnH1 := (hMH1 x hxc).trans (le_max_left MH1 0)
        have hnG1 := (hMG1 x hxc).trans (le_max_left MG1 0)
        have htri : ‖deriv H1 x * tFun r x - H1 x / (2 * (r : ℂ) * tFun r x) + deriv G1 x‖ ≤
            max MH1 0 * ‖tFun r x‖ + max MH0 0 / (2 * r * ‖tFun r x‖) + max MG1 0 := by
          calc _ ≤ ‖deriv H1 x * tFun r x - H1 x / (2 * (r : ℂ) * tFun r x)‖ + ‖deriv G1 x‖ :=
                norm_add_le _ _
            _ ≤ ‖deriv H1 x * tFun r x‖ + ‖H1 x / (2 * (r : ℂ) * tFun r x)‖ + ‖deriv G1 x‖ := by
                linarith [norm_sub_le (deriv H1 x * tFun r x) (H1 x / (2 * (r : ℂ) * tFun r x))]
            _ = ‖deriv H1 x‖ * ‖tFun r x‖ + ‖H1 x‖ / (2 * r * ‖tFun r x‖) + ‖deriv G1 x‖ := by
                simp [Complex.norm_real, abs_of_pos hr0]
            _ ≤ _ := by gcongr
        have hmul := mul_le_mul_of_nonneg_right htri ht_pos.le
        have hsimp : (max MH1 0 * ‖tFun r x‖ + max MH0 0 / (2 * r * ‖tFun r x‖) + max MG1 0) *
            ‖tFun r x‖ =
            max MH1 0 * ‖tFun r x‖ ^ 2 + max MH0 0 / (2 * r) + max MG1 0 * ‖tFun r x‖ := by
          field_simp [ht_pos.ne', hr0.ne']
        rw [hsimp] at hmul
        refine hmul.trans ?_
        have hC_ge : max MH1 0 * 2 + max MH0 0 / (2 * r) + max MG1 0 * Real.sqrt 2 ≤ C :=
          le_max_right _ _
        have h1 : max MH1 0 * ‖tFun r x‖ ^ 2 ≤ max MH1 0 * 2 := by gcongr
        have h2 : max MG1 0 * ‖tFun r x‖ ≤ max MG1 0 * Real.sqrt 2 := by gcongr
        linarith
      · have hxK : x ∈ Metric.closedBall (0 : ℂ) r \ Metric.ball (r : ℂ) ρ0 :=
          ⟨Metric.ball_subset_closedBall hx, hxr⟩
        rw [le_div_iff₀ hsq_pos]
        have h1 := (hM1 x hxK).trans (le_max_left M1 0)
        have hC_ge : max M1 0 * Real.sqrt 2 ≤ C := le_max_left _ _
        nlinarith [le_max_right M1 0]
    obtain ⟨C, hC, hCb⟩ := hbd
    set B1 : ℝ := Real.exp 1 * C * (1 / Real.pi + 2)
    have hcoeff := circle_coeff_bound_sqrt hr0 hC (hE1_diff.mono hball_sub) hCb
    refine squeeze_zero_norm' (a := fun n : ℕ => B1 * r / Real.sqrt (n : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Real.norm_of_nonneg (by positivity)]
      have hid : iteratedDeriv (m + 1) E 0 = iteratedDeriv m (deriv E) 0 := by
        rw [iteratedDeriv_succ']
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℝ)) * (m.factorial : ℝ) := by
        simp [Nat.factorial_succ]
      have h1 : ‖iteratedDeriv (m + 1) E 0 / ((m + 1).factorial : ℂ)‖ * r ^ (m + 1) =
          (‖iteratedDeriv m (deriv E) 0 / (m.factorial : ℂ)‖ * r ^ m) * (r / ((m : ℝ) + 1)) := by
        rw [hid, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, hfac, pow_succ]
        field_simp
      rw [h1]
      have hpow : ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) - 3 / 2) = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
          ← Real.sqrt_eq_rpow]
      simp only [Nat.cast_one]
      rw [hpow, div_inv_eq_mul]
      have hcm := hcoeff m
      have hsimp : r / ((m : ℝ) + 1) * Real.sqrt ((m + 1 : ℕ) : ℝ) =
          r / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm1]
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hsq : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
          Real.mul_self_sqrt hpos.le
        have hsq_ne : Real.sqrt ((m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        rw [div_mul_eq_mul_div, div_eq_div_iff hpos.ne' hsq_ne, mul_assoc, hsq]
      rw [mul_assoc, hsimp]
      calc (‖iteratedDeriv m (deriv E) 0 / (m.factorial : ℂ)‖ * r ^ m) *
              (r / Real.sqrt ((m + 1 : ℕ) : ℝ))
          ≤ B1 * (r / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by gcongr
        _ = B1 * r / Real.sqrt ((m + 1 : ℕ) : ℝ) := by ring
    · exact tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  | k' + 2 =>
    -- Unified bound `‖E x‖ ≤ C / ‖1 - x/r‖^(k' + 1)` for `k = k' + 2 ≥ 2`!
    have hk_ne : k ≠ 0 := by omega
    have hE_eq : E = fun x => Yk r k x - (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1) := by
      dsimp only [E]; rw [if_neg hk_ne]
    have hPGk := PGPair_differentiableOn hr_lo hr_hi hQ k
    set Fk := fun x => (PGPair r k x).1
    set Gk := fun x => (PGPair r k x).2
    let Hk : ℂ → ℂ := Function.update
      (fun z => (Fk z - Fk (r : ℂ)) / (1 - z / (r : ℂ))) (r : ℂ)
      (-(r : ℂ) * deriv Fk (r : ℂ))
    have hHk_diff : DifferentiableOn ℂ Hk (Metric.ball (r : ℂ) ρ1) := by
      have hr_mem : (r : ℂ) ∈ Metric.ball (r : ℂ) ρ1 := Metric.mem_ball_self (by norm_num [ρ1])
      have hF_at : DifferentiableAt ℂ Fk (r : ℂ) :=
        hPGk.1.differentiableAt (Metric.isOpen_ball.mem_nhds hr_mem)
      have hlim : Tendsto (fun z => (Fk z - Fk (r : ℂ)) / (1 - z / (r : ℂ)))
          (𝓝[≠] (r : ℂ)) (𝓝 (-(r : ℂ) * deriv Fk (r : ℂ))) := by
        have hderiv : Tendsto (fun z => (Fk z - Fk (r : ℂ)) / (z - (r : ℂ)))
            (𝓝[≠] (r : ℂ)) (𝓝 (deriv Fk (r : ℂ))) :=
          hF_at.hasDerivAt.tendsto_slope.congr fun z => by simp [slope_def_field]
        refine (hderiv.const_mul (-(r : ℂ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hzr : z ≠ (r : ℂ) := hz
        have hsub : z - (r : ℂ) ≠ 0 := sub_ne_zero.mpr hzr
        have h1m : 1 - z / (r : ℂ) ≠ 0 := by
          intro h; exact hzr (by have := sub_eq_zero.mp h; rw [eq_div_iff hrc0] at this; simpa using this.symm)
        field_simp [hrc0, hsub, h1m]; ring
      have hdiff_p : DifferentiableOn ℂ (fun z => (Fk z - Fk (r : ℂ)) / (1 - z / (r : ℂ)))
          (Metric.ball (r : ℂ) ρ1 \ {(r : ℂ)}) := by
        intro z hz
        have hzr : z ≠ (r : ℂ) := by simpa using hz.2
        have h1m : 1 - z / (r : ℂ) ≠ 0 := by
          intro h; exact hzr (by have := sub_eq_zero.mp h; rw [eq_div_iff hrc0] at this; simpa using this.symm)
        have hnum : DifferentiableWithinAt ℂ (fun w => Fk w - Fk (r : ℂ))
            (Metric.ball (r : ℂ) ρ1 \ {(r : ℂ)}) z :=
          ((hPGk.1 z hz.1).sub (differentiableWithinAt_const _)).mono Set.sdiff_subset
        exact hnum.div (by fun_prop) h1m
      have hrem := Complex.differentiableOn_update_limUnder_of_isLittleO
        (Metric.isOpen_ball.mem_nhds hr_mem) hdiff_p (by
          have hsub_t : Tendsto (fun z : ℂ => z - (r : ℂ)) (𝓝[≠] (r : ℂ)) (𝓝 0) := by
            have hc : ContinuousAt (fun z : ℂ => z - (r : ℂ)) (r : ℂ) := by fun_prop
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          have h1 := hsub_t.mul hlim
          rw [zero_mul] at h1
          rw [Asymptotics.isLittleO_iff_tendsto' (by
            filter_upwards [self_mem_nhdsWithin] with z hz h0'
            exfalso; exact inv_ne_zero (sub_ne_zero.mpr hz) h0')]
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          rw [div_inv_eq_mul, mul_comm]; simp [div_self hrc0])
      rw [hlim.limUnder_eq] at hrem; exact hrem
    have hE_near : ∀ x ∈ Metric.ball (r : ℂ) ρ1 ∩ slitDisk r,
        E x = (Hk x * tFun r x + Gk x) / (1 - x / (r : ℂ)) ^ (k' + 1) := by
      intro x hx
      have hxr : x ≠ (r : ℂ) := slitDisk_ne_r hr0 hx.2
      have h1m : 1 - x / (r : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hx.2.2
      have ht0 : tFun r x ≠ 0 := tFun_ne_zero r x
      have hp := pEval_PGPair hr_lo hr_hi hQ k x hx
      have hexpk : expT k = 2 * k - 1 := by rw [hk]; simp [expT]; omega
      rw [hexpk, pEval] at hp
      rw [hE_eq]; dsimp only
      have hYk : Yk r k x = (Fk x + Gk x * tFun r x) / tFun r x ^ (2 * k - 1) := by
        rw [eq_div_iff (pow_ne_zero _ ht0)]; linear_combination hp.symm
      have hHk_eq : Hk x = (Fk x - Fk (r : ℂ)) / (1 - x / (r : ℂ)) :=
        Function.update_of_ne hxr _ _
      rw [hYk, hHk_eq, ← tFun_sq h1m, ← pow_mul]
      have hexp2 : 2 * (k' + 1) + 1 = 2 * k - 1 := by omega
      rw [← hexp2, pow_succ, inv_pow]
      field_simp [ht0, pow_ne_zero (2 * (k' + 1)) ht0]
      ring
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.ball (0 : ℂ) r,
        ‖E x‖ ≤ C / ‖1 - x / (r : ℂ)‖ ^ (k' + 1) := by
      obtain ⟨M1, hM1⟩ := hK_compact.exists_bound_of_continuousOn (hE_diff.continuousOn.mono hK_sub)
      have hcl_c : IsCompact (Metric.closedBall (r : ℂ) ρ0) := isCompact_closedBall _ _
      obtain ⟨MH, hMH⟩ := hcl_c.exists_bound_of_continuousOn (hHk_diff.continuousOn.mono hcl_sub)
      obtain ⟨MG, hMG⟩ := hcl_c.exists_bound_of_continuousOn (hPGk.2.continuousOn.mono hcl_sub)
      set C : ℝ := max (max M1 0 * 2 ^ (k' + 1)) (max MH 0 * Real.sqrt 2 + max MG 0)
      refine ⟨C, by positivity, fun x hx => ?_⟩
      have hxs : x ∈ slitDisk r := hball_sub hx
      have h1m_pos : 0 < ‖1 - x / (r : ℂ)‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hxs.2)
      have h1mp_pos : 0 < ‖1 - x / (r : ℂ)‖ ^ (k' + 1) := pow_pos h1m_pos _
      by_cases hxr : x ∈ Metric.ball (r : ℂ) ρ0
      · have hxc : x ∈ Metric.closedBall (r : ℂ) ρ0 := Metric.ball_subset_closedBall hxr
        rw [hE_near x ⟨hcl_sub hxc, hxs⟩, norm_div, norm_pow]
        gcongr
        have ht_le : ‖tFun r x‖ ≤ Real.sqrt 2 := by
          rw [ht_norm x hx]; exact Real.sqrt_le_sqrt (h1m_le2 x hx)
        have hnH := (hMH x hxc).trans (le_max_left MH 0)
        have hnG := (hMG x hxc).trans (le_max_left MG 0)
        calc ‖Hk x * tFun r x + Gk x‖ ≤ ‖Hk x * tFun r x‖ + ‖Gk x‖ := norm_add_le _ _
          _ = ‖Hk x‖ * ‖tFun r x‖ + ‖Gk x‖ := by rw [norm_mul]
          _ ≤ max MH 0 * Real.sqrt 2 + max MG 0 := by gcongr
          _ ≤ C := le_max_right _ _
      · have hxK : x ∈ Metric.closedBall (0 : ℂ) r \ Metric.ball (r : ℂ) ρ0 :=
          ⟨Metric.ball_subset_closedBall hx, hxr⟩
        rw [le_div_iff₀ h1mp_pos]
        have h1 := (hM1 x hxK).trans (le_max_left M1 0)
        have h2 : ‖1 - x / (r : ℂ)‖ ^ (k' + 1) ≤ 2 ^ (k' + 1) :=
          pow_le_pow_left₀ h1m_pos.le (h1m_le2 x hx) _
        have hC_ge : max M1 0 * 2 ^ (k' + 1) ≤ C := le_max_left _ _
        calc ‖E x‖ * ‖1 - x / (r : ℂ)‖ ^ (k' + 1)
            ≤ max M1 0 * 2 ^ (k' + 1) := by gcongr
          _ ≤ C := hC_ge
    obtain ⟨C, hC, hCb⟩ := hbd
    cases k' with
    | zero =>
      -- `k = 2`: `O(log(π(n + 2))) / √n → 0`
      have hcoeff := circle_coeff_bound_one hr0 hC (hE_diff.mono hball_sub) (by
        intro x hx; simpa using hCb x hx)
      refine squeeze_zero_norm' (a := fun n : ℕ =>
          Real.exp 1 * C * (1 / Real.pi + Real.log (Real.pi * ((n : ℝ) + 2))) /
            Real.sqrt (n : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_of_nonneg (by positivity)]
        have hpow : (n : ℝ) ^ (((0 + 2 : ℕ) : ℝ) - 3 / 2) = Real.sqrt (n : ℝ) := by
          rw [show (((0 + 2 : ℕ) : ℝ) - 3 / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        rw [hpow]
        exact div_le_div_of_nonneg_right (hcoeff n) (by positivity)
      · have hlog_lim : Tendsto (fun n : ℕ =>
            Real.log (Real.pi * ((n : ℝ) + 2)) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
            simpa [Real.rpow_neg] using
              (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
          have h2 : Tendsto (fun n : ℕ => Real.pi * ((n : ℝ) + 2)) atTop atTop :=
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop Real.pi_pos
          have h3 := h1.comp h2
          have hrat : Tendsto (fun n : ℕ =>
              (Real.pi * ((n : ℝ) + 2)) ^ (1 / 2 : ℝ) / Real.sqrt (n : ℝ)) atTop
              (𝓝 (Real.sqrt Real.pi)) := by
            have hlin : Tendsto (fun n : ℕ => Real.pi * (1 + 2 / (n : ℝ))) atTop (𝓝 Real.pi) := by
              have h0 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              simpa [add_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul Real.pi
            refine (Real.continuous_sqrt.continuousAt.tendsto.comp hlin).congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
            dsimp only [Function.comp_apply]
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_div (by positivity)]
            congr 1; rw [mul_div_assoc]; congr 1; field_simp [hn0.ne']
          have hprod := h3.mul hrat
          rw [zero_mul] at hprod
          refine hprod.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hne : (Real.pi * ((n : ℝ) + 2)) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
          dsimp only [Function.comp_apply]
          field_simp [hne]
        have hconst_lim : Tendsto (fun n : ℕ => (1 / Real.pi) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        have htot := (hconst_lim.add hlog_lim).const_mul (Real.exp 1 * C)
        rw [add_zero, mul_zero] at htot
        refine htot.congr fun n => ?_; ring
    | succ k'' =>
      -- `k = k'' + 3 ≥ 3`, `p = k'' + 2 ≥ 2`: `O((n + 2)^(k'' + 1)) / n^(k'' + 3/2) = O(1/√n) → 0`
      set p := k'' + 2
      have hcoeff := circle_coeff_bound_pow hr0 hC (by omega : 2 ≤ p) (hE_diff.mono hball_sub) hCb
      set B2 : ℝ := Real.exp 1 * C * (1 / Real.pi + Real.pi ^ (p - 1)) * 3 ^ (p - 1)
      refine squeeze_zero_norm' (a := fun n : ℕ => B2 / Real.sqrt (n : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_of_nonneg (by positivity)]
        have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpow : (n : ℝ) ^ (((k'' + 1 + 2 : ℕ) : ℝ) - 3 / 2) =
            (n : ℝ) ^ (p - 1) * Real.sqrt (n : ℝ) := by
          have hexp : (((k'' + 1 + 2 : ℕ) : ℝ) - 3 / 2) = ((p - 1 : ℕ) : ℝ) + 1 / 2 := by
            simp only [p]; push_cast; ring
          rw [hexp, Real.rpow_add hn0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
        rw [hpow]
        have hle3 : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by linarith
        have hpow_le : ((n : ℝ) + 2) ^ (p - 1) ≤ 3 ^ (p - 1) * (n : ℝ) ^ (p - 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle3 _
        have hcm := hcoeff n
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hn0)]
        have h1 : ‖iteratedDeriv n E 0 / (n.factorial : ℂ)‖ * r ^ n ≤
            B2 * (n : ℝ) ^ (p - 1) := by
          calc _ ≤ Real.exp 1 * C * (1 / Real.pi + Real.pi ^ (p - 1)) * ((n : ℝ) + 2) ^ (p - 1) := hcm
            _ ≤ Real.exp 1 * C * (1 / Real.pi + Real.pi ^ (p - 1)) *
                  (3 ^ (p - 1) * (n : ℝ) ^ (p - 1)) := by gcongr
            _ = B2 * (n : ℝ) ^ (p - 1) := by ring
        nlinarith [Real.sqrt_pos.mpr hn0]
      · exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-! ## Section 5: Explicit singular-term Taylor coefficients, Stirling, and `OMA.solution` -/

/-- Standard `tStd z = √(1 - z)` on `Metric.ball 0 1`. -/
private noncomputable def tStd (z : ℂ) : ℂ := Complex.exp (Complex.log (1 - z) / 2)

/-- Odd negative powers `gOdd m z = (1 - z)^{-(2m + 1)/2}` on `Metric.ball 0 1`. -/
private noncomputable def gOdd (m : ℕ) (z : ℂ) : ℂ := (tStd z)⁻¹ ^ (2 * m + 1)

private lemma mem_slitPlane_one_sub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma tStd_sq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : tStd z ^ 2 = 1 - z := by
  unfold tStd; rw [sq, ← Complex.exp_add, add_halves]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (mem_slitPlane_one_sub hz))

private lemma tStd_ne_zero (z : ℂ) : tStd z ≠ 0 := Complex.exp_ne_zero _

private lemma hasDerivAt_tStd {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt tStd (-(1 / 2) * (tStd z)⁻¹) z := by
  have hlin : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hlog : HasDerivAt Complex.log (1 - z)⁻¹ (1 - z) :=
    Complex.hasDerivAt_log (mem_slitPlane_one_sub hz)
  have hexp := ((hlog.comp z hlin).div_const 2).cexp
  refine hexp.congr_deriv ?_
  dsimp only [Function.comp_apply]
  have hcexp : cexp (Complex.log (1 - z) / 2) = tStd z := rfl
  rw [hcexp, ← tStd_sq hz]
  field_simp [tStd_ne_zero z]

private lemma hasDerivAt_gOdd (m : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (gOdd m) (((2 * m + 1 : ℕ) : ℂ) / 2 * gOdd (m + 1) z) z := by
  have hinv : HasDerivAt (fun w => (tStd w)⁻¹) ((1 / 2) * (tStd z)⁻¹ ^ 3) z := by
    have h1 := (hasDerivAt_tStd hz).inv (tStd_ne_zero z)
    have hval : -(-(1 / 2) * (tStd z)⁻¹) / tStd z ^ 2 = (1 / 2) * (tStd z)⁻¹ ^ 3 := by
      field_simp [tStd_ne_zero z]
    rwa [hval] at h1
  have hpow := hinv.pow (2 * m + 1)
  have hval : ((2 * m + 1 : ℕ) : ℂ) * (tStd z)⁻¹ ^ (2 * m + 1 - 1) * ((1 / 2) * (tStd z)⁻¹ ^ 3) =
      ((2 * m + 1 : ℕ) : ℂ) / 2 * gOdd (m + 1) z := by
    unfold gOdd
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this]
    have h2 : (tStd z)⁻¹ ^ (2 * m) * (tStd z)⁻¹ ^ 3 = (tStd z)⁻¹ ^ (2 * (m + 1) + 1) := by
      rw [← pow_add]; exact congrArg ((tStd z)⁻¹ ^ ·) (by omega)
    linear_combination (((2 * m + 1 : ℕ) : ℂ) / 2) * h2
  rwa [hval] at hpow

private lemma gOdd_differentiableOn (m : ℕ) : DifferentiableOn ℂ (gOdd m) (Metric.ball 0 1) :=
  fun _ hz => (hasDerivAt_gOdd m hz).differentiableAt.differentiableWithinAt

private lemma tStd_differentiableOn : DifferentiableOn ℂ tStd (Metric.ball 0 1) :=
  fun _ hz => (hasDerivAt_tStd hz).differentiableAt.differentiableWithinAt

/-- Exact Taylor coefficient of `(1 - z)^{-1/2}`: `Nat.centralBinom n / 4 ^ n`. -/
private lemma taylor_gOdd_zero (n : ℕ) :
    iteratedDeriv n (gOdd 0) 0 / (n.factorial : ℂ) =
      ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n : ℝ) := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hcd : ContDiffAt ℂ ⊤ (gOdd 0) 0 :=
    ((gOdd_differentiableOn 0).analyticAt (Metric.isOpen_ball.mem_nhds h0_mem)).contDiffAt
  have hcd' : ContDiffAt ℂ ⊤ (deriv (gOdd 0)) 0 :=
    (((gOdd_differentiableOn 0).deriv Metric.isOpen_ball).analyticAt
      (Metric.isOpen_ball.mem_nhds h0_mem)).contDiffAt
  -- ODE: `2 * (1 - z) * deriv (gOdd 0) z = gOdd 0 z` near `0`
  have hode : (fun z => (2 * (1 - z)) * deriv (gOdd 0) z) =ᶠ[𝓝 0] gOdd 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem] with z hz
    rw [(hasDerivAt_gOdd 0 hz).deriv]
    unfold gOdd
    simp only [Nat.mul_zero, zero_add, Nat.cast_one, pow_one, mul_one]
    have hsq := tStd_sq hz
    rw [← hsq, inv_pow]; field_simp [tStd_ne_zero z]
  have ht_ode := taylorPS_congr hode
  have hcd_lin : ContDiffAt ℂ ⊤ (fun z : ℂ => 2 * (1 - z)) 0 :=
    contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)
  have ht_lin : taylorPS (fun z : ℂ => 2 * (1 - z)) = PowerSeries.C 2 * (1 - PowerSeries.X) := by
    rw [taylorPS_mul (f := fun _ => (2 : ℂ)) (g := fun z => 1 - z)
        contDiffAt_const (contDiffAt_const.sub contDiffAt_id),
      taylorPS_const]
    change PowerSeries.C 2 * taylorPS (fun x : ℂ => 1 - id x) = _
    rw [taylorPS_sub (f := fun _ => (1 : ℂ)) (g := id) contDiffAt_const contDiffAt_id,
      taylorPS_const, map_one, taylorPS_id]
  rw [taylorPS_mul hcd_lin hcd', ht_lin] at ht_ode
  -- Extract the 2-term recurrence for `c n := iteratedDeriv n (gOdd 0) 0 / n!`
  have hrec : ∀ m : ℕ,
      2 * ((m + 1 : ℕ) : ℂ) * (iteratedDeriv (m + 1) (gOdd 0) 0 / ((m + 1).factorial : ℂ)) =
      ((2 * m + 1 : ℕ) : ℂ) * (iteratedDeriv m (gOdd 0) 0 / (m.factorial : ℂ)) := by
    intro m
    have hcm := congrArg (PowerSeries.coeff m) ht_ode
    have hmul : PowerSeries.C (2 : ℂ) * (1 - PowerSeries.X) * taylorPS (deriv (gOdd 0)) =
        PowerSeries.C 2 * taylorPS (deriv (gOdd 0)) -
        PowerSeries.C 2 * (PowerSeries.X * taylorPS (deriv (gOdd 0))) := by ring
    rw [hmul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hcm
    have hderiv_c : ∀ j : ℕ, PowerSeries.coeff j (taylorPS (deriv (gOdd 0))) =
        ((j + 1 : ℕ) : ℂ) * (iteratedDeriv (j + 1) (gOdd 0) 0 / ((j + 1).factorial : ℂ)) := by
      intro j
      rw [taylorPS_coeff, ← iteratedDeriv_succ', Nat.factorial_succ]
      have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      push_cast; field_simp [hj1, hjf]
    cases m with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, hderiv_c, taylorPS_coeff] at hcm
      simpa using hcm
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, hderiv_c (m + 1), hderiv_c m, taylorPS_coeff] at hcm
      push_cast at hcm ⊢
      linear_combination hcm
  induction n with
  | zero =>
    simp [gOdd, tStd]
  | succ n ih =>
    have h1 := hrec n
    rw [ih] at h1
    have hcb : ((n + 1 : ℝ) * (Nat.centralBinom (n + 1) : ℝ)) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcbC : ((n + 1 : ℂ) * (Nat.centralBinom (n + 1) : ℂ)) =
        2 * (2 * (n : ℂ) + 1) * (Nat.centralBinom n : ℂ) := by exact_mod_cast hcb
    push_cast at h1 ⊢
    apply mul_left_cancel₀ (show (2 * ((n : ℂ) + 1)) ≠ 0 by
      have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_ne_zero two_ne_zero this)
    rw [h1, pow_succ]
    field_simp
    linear_combination -2 * hcbC

/-- Local scaling lemma for derivatives of `z ↦ g (z / r)` on `B(0, ‖r‖)`. -/
private lemma iteratedDeriv_div_const {g : ℂ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    ∀ x ∈ Metric.ball (0 : ℂ) ‖r‖,
      iteratedDeriv n (fun z => g (z / r)) x = r⁻¹ ^ n * iteratedDeriv n g (x / r) := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hopen : IsOpen (Metric.ball (0 : ℂ) ‖r‖) := Metric.isOpen_ball
    have hev : iteratedDeriv n (fun z => g (z / r)) =ᶠ[𝓝 x]
        fun z => r⁻¹ ^ n * iteratedDeriv n g (z / r) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => ih z hz
    rw [hev.deriv_eq]
    have hxr : x / r ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_div] at hx ⊢
      rwa [div_lt_one (norm_pos_iff.mpr hr)]
    have hdiff_n : DifferentiableOn ℂ (iteratedDeriv n g) (Metric.ball 0 1) := by
      clear ih hev hx hxr x
      induction n with
      | zero => simpa using hg
      | succ k ihk => simpa [iteratedDeriv_succ] using ihk.deriv Metric.isOpen_ball
    have hd : HasDerivAt (iteratedDeriv n g) (deriv (iteratedDeriv n g) (x / r)) (x / r) :=
      (hdiff_n.differentiableAt (Metric.isOpen_ball.mem_nhds hxr)).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ => z / r) r⁻¹ x := by
      simpa using (hasDerivAt_id x).div_const r
    have hcomp := ((hd.comp x hlin).const_mul (r⁻¹ ^ n)).deriv
    dsimp only [Function.comp_apply] at hcomp
    rw [hcomp, pow_succ]; ring

/-- Scaling lemma: `iteratedDeriv n (fun x => g (x / r)) 0 = r⁻¹ ^ n * iteratedDeriv n g 0`. -/
private lemma iteratedDeriv_div_const_zero {g : ℂ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    iteratedDeriv n (fun x => g (x / r)) 0 = r⁻¹ ^ n * iteratedDeriv n g 0 := by
  simpa using iteratedDeriv_div_const hr hg n 0 (Metric.mem_ball_self (norm_pos_iff.mpr hr))

/-- Stirling asymptotic for central binomial coefficients: `√(π n) * C(2n, n) / 4^n → 1`. -/
private lemma tendsto_centralBinom_div_four_pow :
    Tendsto (fun n : ℕ => ((Nat.centralBinom n : ℝ) / (4 : ℝ) ^ n) * Real.sqrt (Real.pi * (n : ℝ)))
      atTop (𝓝 1) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hlim : Tendsto (fun n : ℕ =>
      Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2 * Real.sqrt Real.pi)
      atTop (𝓝 (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 * Real.sqrt Real.pi)) :=
    (hst2.div (hst.pow 2) (pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne')).mul tendsto_const_nhds
  have hval : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 * Real.sqrt Real.pi = 1 := by
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hne]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hcb : (Nat.centralBinom n : ℝ) * ((n.factorial : ℝ) ^ 2) = ((2 * n).factorial : ℝ) := by
    have h1 : Nat.centralBinom n * (n.factorial * n.factorial) = (2 * n).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      simpa [Nat.centralBinom, two_mul, mul_assoc] using this
    exact_mod_cast (by simpa [sq] using h1 : Nat.centralBinom n * n.factorial ^ 2 = (2 * n).factorial)
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hsq2 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq4 : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    rw [show (2 * ((2 * n : ℕ) : ℝ)) = 4 * (n : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  have hpow2 : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    rw [show ((2 * n : ℕ) : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by push_cast; ring,
      mul_pow]
    congr 1
    · rw [pow_mul]; norm_num
    · rw [mul_comm 2 n, pow_mul]
  have hsq_n : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsq_pi : Real.sqrt (Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul Real.pi_pos.le (n : ℝ)
  unfold Stirling.stirlingSeq
  rw [hsq4, hpow2, hsq_pi, ← hcb]
  have hne_p : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero hn0.ne' hexp)
  have hne_sq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  field_simp [hnf, hne_p, hne_sq, hsq2]
  rw [hsq_n, Real.sq_sqrt hn0.le]
  ring

/-- Singular-term Taylor coefficient asymptotics for every `k ≥ 1`. -/
private lemma tendsto_gOdd_taylor (m : ℕ) :
    let c_m : ℝ := (2 : ℝ) ^ m / (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)) / Real.sqrt Real.pi
    Tendsto (fun n : ℕ =>
        (iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ)).re /
          (c_m * (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2)))
      atTop (𝓝 1) := by
  induction m with
  | zero =>
    dsimp only
    simp only [pow_zero, Finset.range_zero, Finset.prod_empty, div_one, zero_add, Nat.cast_one]
    refine tendsto_centralBinom_div_four_pow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [taylor_gOdd_zero n, Complex.ofReal_re,
      show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hn0.le,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le (n : ℝ)]
    have h1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    field_simp [h1, h2]
  | succ m ih =>
    dsimp only at ih ⊢
    -- From `deriv (gOdd m) = ((2m+1)/2) * gOdd (m+1)` near `0`:
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have hderiv_ev : deriv (gOdd m) =ᶠ[𝓝 0]
        fun z => (((2 * m + 1 : ℕ) : ℂ) / 2) * gOdd (m + 1) z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem] with z hz
      exact (hasDerivAt_gOdd m hz).deriv
    have hrel : ∀ n : ℕ,
        (iteratedDeriv n (gOdd (m + 1)) 0 / (n.factorial : ℂ)).re =
          (2 / ((2 * m + 1 : ℕ) : ℝ)) * ((n : ℝ) + 1) *
          (iteratedDeriv (n + 1) (gOdd m) 0 / ((n + 1).factorial : ℂ)).re := by
      intro n
      have hd := hderiv_ev.iteratedDeriv_eq n
      rw [← iteratedDeriv_succ', iteratedDeriv_const_mul_field] at hd
      have h2m1 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
      have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hC : iteratedDeriv n (gOdd (m + 1)) 0 / (n.factorial : ℂ) =
          (((2 / ((2 * m + 1 : ℕ) : ℝ)) * ((n : ℝ) + 1) : ℝ) : ℂ) *
            (iteratedDeriv (n + 1) (gOdd m) 0 / ((n + 1).factorial : ℂ)) := by
        rw [hd, Nat.factorial_succ]
        push_cast; field_simp [h2m1, hnf, hn1]
      rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    -- Shift `ih` by `n ↦ n + 1` and multiply by `(n + 1) / n` ratio tending to `1`
    have hshift := ih.comp (tendsto_add_atTop_nat 1)
    have hpow_rat : Tendsto (fun n : ℕ =>
        (((n : ℝ) + 1) / (n : ℝ)) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) * (((n : ℝ) + 1) / (n : ℝ)))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h10 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
        refine h10.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      have h2 := (Real.continuousAt_rpow_const (1 : ℝ) (((m + 1 : ℕ) : ℝ) - 3 / 2)
        (Or.inl one_ne_zero)).tendsto.comp h1
      simpa using h2.mul h1
    have hprod := hshift.mul hpow_rat
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [Function.comp_apply]
    rw [hrel n, Finset.prod_range_succ, pow_succ]
    have hpow_split : (n : ℝ) ^ (((m + 1 + 1 : ℕ) : ℝ) - 3 / 2) =
        (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) * (n : ℝ) := by
      have : (((m + 1 + 1 : ℕ) : ℝ) - 3 / 2) = (((m + 1 : ℕ) : ℝ) - 3 / 2) + 1 := by
        push_cast; ring
      rw [this, Real.rpow_add hn0, Real.rpow_one]
    have hdiv_rpow : (((n : ℝ) + 1) / (n : ℝ)) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) =
        ((n + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) /
          (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) := by
      rw [Real.div_rpow hn1.le hn0.le]; push_cast; rfl
    rw [hpow_split, hdiv_rpow]
    have hprod_ne : (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (by omega)
    have h2m1_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hrp1 : ((n + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hrp2 : (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    field_simp [hprod_ne, h2m1_ne, hsq_pi, hrp1, hrp2, hn0.ne']

/-- Exact combinatorial identity linking Catalan leading coefficients and `c_m` to `1 / k!`. -/
private lemma catalan_prod_identity (m : ℕ) :
    (2 : ℝ) * (catalan m : ℝ) / (4 : ℝ) ^ (m + 1) *
      ((2 : ℝ) ^ m / (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ))) =
    (1 / 2 : ℝ) / ((m + 1).factorial : ℝ) := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    have hcat_cb : ((m + 2 : ℝ)) * (catalan (m + 1) : ℝ) = (Nat.centralBinom (m + 1) : ℝ) := by
      have := catalan_eq_centralBinom_div (m + 1)
      have hdvd : (m + 2) ∣ Nat.centralBinom (m + 1) := by
        simpa using Nat.succ_dvd_centralBinom (m + 1)
      have h1 : (m + 2) * catalan (m + 1) = Nat.centralBinom (m + 1) := by
        rw [this]; exact Nat.mul_div_cancel' hdvd
      exact_mod_cast h1
    have hcat_cb0 : ((m + 1 : ℝ)) * (catalan m : ℝ) = (Nat.centralBinom m : ℝ) := by
      have := catalan_eq_centralBinom_div m
      have hdvd : (m + 1) ∣ Nat.centralBinom m := Nat.succ_dvd_centralBinom m
      have h1 : (m + 1) * catalan m = Nat.centralBinom m := by
        rw [this]; exact Nat.mul_div_cancel' hdvd
      exact_mod_cast h1
    have hcb_rec : ((m + 1 : ℝ)) * (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hcat_rec : ((m + 2 : ℝ)) * (catalan (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (catalan m : ℝ) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hm1
      linear_combination (m + 1 : ℝ) * hcat_cb + hcb_rec - 2 * (2 * (m : ℝ) + 1) * hcat_cb0
    rw [Finset.prod_range_succ, pow_succ (4 : ℝ) (m + 1), pow_succ (2 : ℝ) m, Nat.factorial_succ]
    have hprod_ne : (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (by omega)
    have h2m1_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    have hmf_ne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcat_eq : (catalan (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 2) * (catalan m : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hm2_ne]; linarith
    rw [hcat_eq]
    have hstep :
        2 * (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 2) * (catalan m : ℝ)) / ((4 : ℝ) ^ (m + 1) * 4) *
          ((2 : ℝ) ^ m * 2 / ((∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)) * ((2 * m + 1 : ℕ) : ℝ))) =
        (2 * (catalan m : ℝ) / (4 : ℝ) ^ (m + 1) *
          ((2 : ℝ) ^ m / (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)))) / ((m : ℝ) + 2) := by
      push_cast; field_simp [hprod_ne, h2m1_ne, hm2_ne]; ring
    rw [hstep, ih]
    push_cast; field_simp [hm2_ne, hmf_ne]; ring

end A243366Transfer

/-- Full proof of `OMA.R_oeis_a243366_R1.H2`. -/
theorem OMA.solution : OMA.R_oeis_a243366_R1.H2 := by
  intro Y hY d hd_lo hd_hi hd_root
  open Filter Topology A243366Transfer in
  have hd_pos : 0 < d := by linarith
  set r : ℝ := d⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hd_pos
  have hr_lo : (2575 / 10000 : ℝ) ≤ r := by
    simp only [r]; rw [le_inv_comm₀ (by norm_num) hd_pos]; linarith
  have hr_hi : r ≤ 2576 / 10000 := by
    simp only [r]; rw [inv_le_comm₀ hd_pos (by norm_num)]; linarith
  have hQ : 3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
      5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1 = 0 := by
    have hmul : (3 * r ^ 8 + 8 * r ^ 7 + 5 * r ^ 6 + 2 * r ^ 5 +
        5 * r ^ 4 - 12 * r ^ 3 + 10 * r ^ 2 + 2 * r - 1) * d ^ 8 =
        -(d ^ 8 - 2 * d ^ 7 - 10 * d ^ 6 + 12 * d ^ 5 - 5 * d ^ 4 -
          2 * d ^ 3 - 5 * d ^ 2 - 8 * d - 3) := by
      simp only [r]; field_simp [hd_pos.ne']; ring
    rw [hd_root, neg_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 8 hd_pos.ne')
  obtain ⟨_, _, _, _, hB_pos, hbeta_pos, _, _⟩ := real_constants_props hr_lo hr_hi hQ
  set A : ℝ := BReal r / (2 * Real.sqrt Real.pi)
  set b : ℝ := betaReal r
  have hA_pos : 0 < A := div_pos hB_pos (by positivity)
  refine ⟨A, b, hA_pos, hbeta_pos, fun k => ?_⟩
  have hbridge := coeff_Y_eq_taylor hr_lo hr_hi hQ Y hY
  have hrem := remainder_tendsto_zero hr_lo hr_hi hQ k
  dsimp only at hrem
  have hdr : ∀ n : ℕ, d ^ n = (r ^ n)⁻¹ := fun n => by simp [r]
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  cases k with
  | zero =>
    simp only [↓reduceIte, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.cast_zero] at hrem ⊢
    -- Compute main-term asymptotics for `k = 0`: `(-(BReal r)) * [x^n] tFun r x`
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have ht_deriv : deriv tStd =ᶠ[𝓝 0] fun z => -(1 / 2 : ℂ) * gOdd 0 z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_mem] with z hz
      rw [(hasDerivAt_tStd hz).deriv]; simp [gOdd]
    have hmain_lim : Filter.Tendsto (fun n : ℕ =>
        ((-(BReal r) : ℂ) * (iteratedDeriv n (tFun r) 0 / (n.factorial : ℂ))).re * r ^ n /
          (A * (n : ℝ) ^ ((0 : ℝ) - 3 / 2))) Filter.atTop (𝓝 1) := by
      have hcb := tendsto_centralBinom_div_four_pow
      have hshift := hcb.comp (Filter.tendsto_sub_atTop_nat 1)
      have hrat : Filter.Tendsto (fun n : ℕ =>
          Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) Filter.atTop (𝓝 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) Filter.atTop (𝓝 1) := by
          have h0 : Filter.Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) Filter.atTop (𝓝 1) := by
            have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
              (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
          have h10 := h0.inv₀ one_ne_zero
          rw [inv_one] at h10
          refine h10.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 2] with n hn
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hn1 : (n : ℝ) - 1 ≠ 0 := by
            have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          field_simp [hn0, hn1]
        have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h1
        rw [Real.sqrt_one] at hsqrt
        exact hsqrt
      have hprod := hshift.mul hrat
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have htfun_eq : tFun r = fun x => tStd (x / (r : ℂ)) := rfl
      have hid1 : iteratedDeriv (m + 2) (tFun r) 0 =
          (r : ℂ)⁻¹ ^ (m + 2) * iteratedDeriv (m + 2) tStd 0 :=
        iteratedDeriv_div_const_zero hrc0 tStd_differentiableOn (m + 2)
      have hid2 : iteratedDeriv (m + 2) tStd 0 = -(1 / 2 : ℂ) * iteratedDeriv (m + 1) (gOdd 0) 0 := by
        have := ht_deriv.iteratedDeriv_eq (m + 1)
        rw [← iteratedDeriv_succ', iteratedDeriv_const_mul_field] at this
        exact this
      have htg := taylor_gOdd_zero (m + 1)
      have hcoeff_t : iteratedDeriv (m + 2) (tFun r) 0 / ((m + 2).factorial : ℂ) =
          ((((-(1 / (2 * ((m + 2 : ℕ) : ℝ)))) * ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) *
            r⁻¹ ^ (m + 2)) : ℝ) : ℂ) := by
        rw [hid1, hid2, Nat.factorial_succ]
        have hmf : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hstep : (r : ℂ)⁻¹ ^ (m + 2) * (-(1 / 2 : ℂ) * iteratedDeriv (m + 1) (gOdd 0) 0) /
            (((m + 2 : ℕ) : ℂ) * ((m + 1).factorial : ℂ)) =
            -(1 / (2 * ((m + 2 : ℕ) : ℂ))) *
              (iteratedDeriv (m + 1) (gOdd 0) 0 / ((m + 1).factorial : ℂ)) *
              (r : ℂ)⁻¹ ^ (m + 2) := by
          field_simp [hmf, hm2]
        rw [Nat.cast_mul, hstep, htg]
        push_cast; rfl
      rw [hcoeff_t]
      have hre : ((-(BReal r) : ℂ) *
          ((((-(1 / (2 * ((m + 2 : ℕ) : ℝ)))) * ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) *
            r⁻¹ ^ (m + 2)) : ℝ) : ℂ)).re =
          BReal r * (1 / (2 * ((m + 2 : ℕ) : ℝ))) *
            ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) * r⁻¹ ^ (m + 2) := by
        rw [show (-(BReal r) : ℂ) = ((-(BReal r) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [hre]
      have hpow_r : r⁻¹ ^ (m + 2) * r ^ (m + 2) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
      have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpow_n : ((m + 2 : ℕ) : ℝ) ^ ((0 : ℝ) - 3 / 2) =
          (((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ))⁻¹ := by
        rw [zero_sub, Real.rpow_neg hm2_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add hm2_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow_n]
      have hsub1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hnat_sub : m + 2 - 1 = m + 1 := by omega
      simp only [Function.comp_apply, hnat_sub, hsub1]
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div hm2_pos.le]
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm1_pos).ne'
      have hsq2 : Real.sqrt ((m + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm2_pos).ne'
      have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hB_ne : BReal r ≠ 0 := hB_pos.ne'
      simp only [A]
      calc _ = ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) *
              (Real.sqrt Real.pi * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
              (Real.sqrt ((m + 2 : ℕ) : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by rfl
        _ = BReal r * (1 / (2 * ((m + 2 : ℕ) : ℝ))) *
              ((Nat.centralBinom (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) * (r⁻¹ ^ (m + 2) * r ^ (m + 2)) /
              (BReal r / (2 * Real.sqrt Real.pi) *
                (((m + 2 : ℕ) : ℝ) * Real.sqrt ((m + 2 : ℕ) : ℝ))⁻¹) := by
            rw [hpow_r, mul_one]; field_simp [hsq1, hsq2, hsqpi, hB_ne, hm2_pos.ne']
        _ = _ := by ring
    -- Combine main term (`→ 1`) + remainder (`→ 0`)
    have hrem_zero : Filter.Tendsto (fun n : ℕ =>
        (iteratedDeriv n (fun x => Yk r 0 x - (-(BReal r) : ℂ) * tFun r x) 0 / (n.factorial : ℂ)).re *
          r ^ n / (A * (n : ℝ) ^ ((0 : ℝ) - 3 / 2))) Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ =>
          ‖iteratedDeriv n (fun x => Yk r 0 x - (-(BReal r) : ℂ) * tFun r x) 0 / (n.factorial : ℂ)‖ *
            r ^ n / (n : ℝ) ^ ((0 : ℝ) - 3 / 2) / A) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
        have hden_pos : 0 < (n : ℝ) ^ ((0 : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hn0 _
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hr_pos n),
          abs_of_pos (mul_pos hA_pos hden_pos), div_div, mul_comm ((n : ℝ) ^ ((0 : ℝ) - 3 / 2)) A]
        gcongr
        exact Complex.abs_re_le_norm _
      · simpa using hrem.div_const A
    have hsum_lim := hmain_lim.add hrem_zero
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h0_mem_s : (0 : ℂ) ∈ slitDisk r :=
      ball_r_subset_slitDisk hr_pos (by norm_num [R0]; linarith) (Metric.mem_ball_self hr_pos)
    have hcd1 : ContDiffAt ℂ ⊤ (Yk r 0) 0 :=
      ((Yk_differentiableOn hr_lo hr_hi hQ 0).analyticAt
        ((isOpen_slitDisk r).mem_nhds h0_mem_s)).contDiffAt
    have hcd2 : ContDiffAt ℂ ⊤ (fun x => (-(BReal r) : ℂ) * tFun r x) 0 :=
      contDiffAt_const.mul ((tFun_differentiableOn r).analyticAt
        ((isOpen_slitDisk r).mem_nhds h0_mem_s)).contDiffAt
    have hsub_id : iteratedDeriv n (fun x => Yk r 0 x - (-(BReal r) : ℂ) * tFun r x) 0 =
        iteratedDeriv n (Yk r 0) 0 - (-(BReal r) : ℂ) * iteratedDeriv n (tFun r) 0 := by
      have h1 : iteratedDeriv n (fun x => Yk r 0 x - (-(BReal r) : ℂ) * tFun r x) 0 =
          iteratedDeriv n (Yk r 0) 0 - iteratedDeriv n (fun x => (-(BReal r) : ℂ) * tFun r x) 0 := by
        change iteratedDeriv n (Yk r 0 - (fun x => (-(BReal r) : ℂ) * tFun r x)) 0 = _
        exact iteratedDeriv_sub (hcd1.of_le (by simp)) (hcd2.of_le (by simp))
      rw [h1, iteratedDeriv_const_mul_field]
    have hbr := congrArg Complex.re (hbridge n 0)
    rw [← Complex.ofReal_ratCast, Complex.ofReal_re] at hbr
    rw [hsub_id, sub_div, mul_div_assoc, Complex.sub_re, hdr n, ← div_eq_mul_inv]
    have hYre : ((PowerSeries.coeff 0 (PowerSeries.coeff n Y) : ℚ) : ℝ) =
        (iteratedDeriv n (Yk r 0) 0 / (n.factorial : ℂ)).re := by
      simpa using hbr
    rw [hYre]
    have hrn : r ^ n ≠ 0 := (pow_pos hr_pos n).ne'
    have hAn : A * (n : ℝ) ^ ((0 : ℝ) - 3 / 2) ≠ 0 :=
      (mul_pos hA_pos (Real.rpow_pos_of_pos (by positivity) _)).ne'
    field_simp [hrn, hAn]; ring
  | succ m =>
    set k := m + 1
    have hk_ne : k ≠ 0 := Nat.succ_ne_zero m
    simp only [hk_ne, ↓reduceIte] at hrem
    have hFk := PGPair_fst_at_r hr_lo hr_hi hQ k (Nat.succ_pos m)
    simp only [k, Nat.add_sub_cancel] at hFk
    have hmain_lim := tendsto_gOdd_taylor m
    dsimp only at hmain_lim
    set cm : ℝ := (2 : ℝ) ^ m / (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)) / Real.sqrt Real.pi
    set Lk : ℝ := 2 * BReal r * (catalan m : ℝ) * (betaReal r / 4) ^ (m + 1)
    have hLk_cm : Lk * cm = A * b ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hid := catalan_prod_identity m
      simp only [Lk, cm, A, b]
      rw [div_pow]
      have h1 : 2 * BReal r * (catalan m : ℝ) * (betaReal r ^ (m + 1) / (4 : ℝ) ^ (m + 1)) *
          ((2 : ℝ) ^ m / (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)) / Real.sqrt Real.pi) =
          (2 * (catalan m : ℝ) / (4 : ℝ) ^ (m + 1) *
            ((2 : ℝ) ^ m / (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)))) *
            (BReal r * betaReal r ^ (m + 1) / Real.sqrt Real.pi) := by ring
      rw [h1, hid]; ring
    have hLk_pos : 0 < Lk := by
      have hcat_pos : (0 : ℝ) < (catalan m : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (by
          rw [catalan_eq_centralBinom_div]
          have hdvd := Nat.succ_dvd_centralBinom m
          have hpos : 0 < Nat.centralBinom m := Nat.centralBinom_pos m
          exact Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.succ_pos m) |>.ne')
      positivity
    have hcoeff_main : Filter.Tendsto (fun n : ℕ =>
        ((PGPair r k (r : ℂ)).1 * (iteratedDeriv n (fun x => (tFun r x)⁻¹ ^ (2 * k - 1)) 0 /
          (n.factorial : ℂ))).re * r ^ n /
          ((A * b ^ k / (k.factorial : ℝ)) * (n : ℝ) ^ ((k : ℝ) - 3 / 2)))
        Filter.atTop (𝓝 1) := by
      refine hmain_lim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hg_eq : (fun x => (tFun r x)⁻¹ ^ (2 * k - 1)) = fun x => gOdd m (x / (r : ℂ)) := by
        ext x; simp only [gOdd, tFun, tStd, k]; congr 1
      rw [hg_eq, iteratedDeriv_div_const_zero hrc0 (gOdd_differentiableOn m), hFk]
      have hre : ((Lk : ℂ) * ((r : ℂ)⁻¹ ^ n * iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ))).re =
          Lk * r⁻¹ ^ n * (iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ)).re := by
        have h1 : (Lk : ℂ) * ((r : ℂ)⁻¹ ^ n * iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ)) =
            (((Lk * r⁻¹ ^ n : ℝ) : ℂ)) * (iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ)) := by
          push_cast; ring
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change _ = ((Lk : ℂ) * ((r : ℂ)⁻¹ ^ n * iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ))).re *
          r ^ n / ((A * b ^ (m + 1) / ((m + 1).factorial : ℝ)) * (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2))
      rw [hre, ← hLk_cm]
      have hpow_r : r⁻¹ ^ n * r ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr_pos.ne', one_pow]
      have hLk_ne : Lk ≠ 0 := hLk_pos.ne'
      have hcm_ne : cm ≠ 0 := by
        have hprod_ne : (∏ j ∈ Finset.range m, ((2 * j + 1 : ℕ) : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (by omega)
        have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        simp only [cm]; positivity
      have hrp_ne : (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      calc (iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ)).re /
              (cm * (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2))
          = Lk * (r⁻¹ ^ n * r ^ n) * (iteratedDeriv n (gOdd m) 0 / (n.factorial : ℂ)).re /
              (Lk * cm * (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 3 / 2)) := by
            rw [hpow_r, mul_one]; field_simp [hLk_ne, hcm_ne, hrp_ne]
        _ = _ := by ring
    set ck : ℝ := A * b ^ k / (k.factorial : ℝ)
    have hck_pos : 0 < ck := by positivity
    have hrem_zero : Filter.Tendsto (fun n : ℕ =>
        (iteratedDeriv n (fun x => Yk r k x - (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1)) 0 /
          (n.factorial : ℂ)).re * r ^ n / (ck * (n : ℝ) ^ ((k : ℝ) - 3 / 2)))
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ =>
          ‖iteratedDeriv n (fun x => Yk r k x - (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1)) 0 /
            (n.factorial : ℂ)‖ * r ^ n / (n : ℝ) ^ ((k : ℝ) - 3 / 2) / ck) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
        have hden_pos : 0 < (n : ℝ) ^ ((k : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hn0 _
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hr_pos n),
          abs_of_pos (mul_pos hck_pos hden_pos), div_div, mul_comm ((n : ℝ) ^ ((k : ℝ) - 3 / 2)) ck]
        gcongr
        exact Complex.abs_re_le_norm _
      · simpa using hrem.div_const ck
    have hsum_lim := hcoeff_main.add hrem_zero
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h0_mem_s : (0 : ℂ) ∈ slitDisk r :=
      ball_r_subset_slitDisk hr_pos (by norm_num [R0]; linarith) (Metric.mem_ball_self hr_pos)
    have hcd1 : ContDiffAt ℂ ⊤ (Yk r k) 0 :=
      ((Yk_differentiableOn hr_lo hr_hi hQ k).analyticAt
        ((isOpen_slitDisk r).mem_nhds h0_mem_s)).contDiffAt
    have hcd2 : ContDiffAt ℂ ⊤ (fun x => (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1)) 0 :=
      contDiffAt_const.mul ((((tFun_differentiableOn r).inv (fun x _ => tFun_ne_zero r x)).pow _).analyticAt
        ((isOpen_slitDisk r).mem_nhds h0_mem_s)).contDiffAt
    have hsub_id :
        iteratedDeriv n (fun x => Yk r k x - (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1)) 0 =
        iteratedDeriv n (Yk r k) 0 -
          (PGPair r k (r : ℂ)).1 * iteratedDeriv n (fun x => (tFun r x)⁻¹ ^ (2 * k - 1)) 0 := by
      have h1 :
          iteratedDeriv n (fun x => Yk r k x - (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1)) 0 =
          iteratedDeriv n (Yk r k) 0 -
            iteratedDeriv n (fun x => (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1)) 0 := by
        change iteratedDeriv n (Yk r k - (fun x => (PGPair r k (r : ℂ)).1 * (tFun r x)⁻¹ ^ (2 * k - 1))) 0 = _
        exact iteratedDeriv_sub (hcd1.of_le (by simp)) (hcd2.of_le (by simp))
      rw [h1, iteratedDeriv_const_mul_field]
    have hbr := congrArg Complex.re (hbridge n k)
    rw [← Complex.ofReal_ratCast, Complex.ofReal_re] at hbr
    rw [hsub_id, sub_div, mul_div_assoc, Complex.sub_re, hdr n]
    have hYre : ((PowerSeries.coeff k (PowerSeries.coeff n Y) : ℚ) : ℝ) =
        (iteratedDeriv n (Yk r k) 0 / (n.factorial : ℂ)).re := by
      simpa using hbr
    rw [hYre]
    have hrn : r ^ n ≠ 0 := (pow_pos hr_pos n).ne'
    have hckn : ck * (n : ℝ) ^ ((k : ℝ) - 3 / 2) ≠ 0 :=
      (mul_pos hck_pos (Real.rpow_pos_of_pos (by positivity) _)).ne'
    change _ = (iteratedDeriv n (Yk r k) 0 / (n.factorial : ℂ)).re /
      (ck * (r ^ n)⁻¹ * (n : ℝ) ^ ((k : ℝ) - 3 / 2))
    field_simp [hrn, hckn]; ring
