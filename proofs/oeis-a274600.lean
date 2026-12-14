import OMAStatements.S_oeis_a274600
import Mathlib

-- Problem: A274600: Coefficients in an asymptotic expansion of sequence A002893.
-- Upstream: formal-conjectures statements/oeis-a274600.lean:0 (declaration OMA.S_oeis_a274600.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The telescoping certificate gives the recurrence for A002893.
section

open OMA.S_oeis_a274600

private def q3 (n k : ℚ) : ℚ := (8) * n ^ 0 * k ^ 3 + (-3) * n ^ 0 * k ^ 4 + (20) * n ^ 1 * k ^ 3 + (-6) * n ^ 1 * k ^ 4 + (16) * n ^ 2 * k ^ 3 + (-3) * n ^ 2 * k ^ 4 + (4) * n ^ 3 * k ^ 3

private def q4 (n k : ℕ) : ℚ := q3 n k * ((n + 2).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) /
  (((n : ℚ) + 1) * ((n : ℚ) + 2)) ^ 2

private lemma q5 (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 1).choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((n : ℚ) + 2) := by
  have h := Nat.choose_mul_succ_eq (n + 1) k
  have h' : ((n + 1).choose k : ℚ) * ((n : ℚ) + 2) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 1 + 1 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  field_simp; linarith

private lemma q6 (n k : ℕ) (hk : k ≤ n + 2) :
    (n.choose k : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
      (((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  rcases Nat.lt_or_ge (n + 1) k with h | h
  · have hk2 : k = n + 2 := by omega
    subst hk2
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    push_cast; ring
  · have h1 := Nat.choose_mul_succ_eq n k
    have h' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - k := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [← this]; exact_mod_cast h1
    rw [q5 n k hk] at h'
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    have : ((n : ℚ) + 2) ≠ 0 := by positivity
    field_simp at h' ⊢; linear_combination h'

private lemma q7 (n k : ℕ) (hk : k ≤ n + 2) :
    ((n + 2).choose (k + 1) : ℚ) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
  have h := Nat.choose_succ_right_eq (n + 2) k
  have h' : ((n + 2).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((n + 2).choose k : ℚ) * ((n : ℚ) + 2 - k) := by
    have : ((n + 2 - k : ℕ) : ℚ) = (n : ℚ) + 2 - k := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [← this]; exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma q8 (k : ℕ) : ((2 * (k + 1)).choose (k + 1) : ℚ) = ((2 * k).choose k : ℚ) * (4 * k + 2) / (k + 1) := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((k : ℚ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℚ) = 2 * (2 * k + 1) * ((2 * k).choose k : ℚ) := by
    exact_mod_cast h
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma q9 (n k : ℕ) (hk : k ≤ n + 2) :
    -9 * ((n : ℚ) + 1) ^ 2 * ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      + (10 * (n : ℚ) ^ 2 + 30 * n + 23) * (((n + 1).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      - ((n : ℚ) + 2) ^ 2 * (((n + 2).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ)) = q4 n (k + 1) - q4 n k := by
  unfold q4
  rw [q7 n k hk, q6 n k hk, q5 n k hk, q8 k]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  have : ((n : ℚ) + 2) ≠ 0 := by positivity
  have : ((k : ℚ) + 1) ≠ 0 := by positivity
  unfold q3
  push_cast
  field_simp
  ring

private lemma q10 (n e : ℕ) : (A002893 n : ℚ) =
    ∑ k ∈ Finset.range (n + 1 + e), ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ)) := by
  induction e with
  | zero => unfold A002893; push_cast; rfl
  | succ e ih =>
    rw [← add_assoc, Finset.sum_range_succ, ← ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem q11 (n : ℕ) : ((n : ℚ) + 2) ^ 2 * A002893 (n + 2) =
    (10 * (n : ℚ) ^ 2 + 30 * n + 23) * A002893 (n + 1) - 9 * ((n : ℚ) + 1) ^ 2 * A002893 n := by
  have htel := Finset.sum_range_sub (q4 n) (n + 3)
  have hsum : ∑ k ∈ Finset.range (n + 3), (-9 * ((n : ℚ) + 1) ^ 2 * ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      + (10 * (n : ℚ) ^ 2 + 30 * n + 23) * (((n + 1).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))
      - ((n : ℚ) + 2) ^ 2 * (((n + 2).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ))) = q4 n (n + 3) - q4 n 0 := by
    rw [← htel]
    exact Finset.sum_congr rfl (fun k hk => q9 n k (by simp at hk; omega))
  have h0 : q4 n 0 = 0 := by simp [q4, q3]
  have h3 : q4 n (n + 3) = 0 := by simp [q4]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h0, h3] at hsum
  rw [q10 n 2, q10 (n + 1) 1, q10 (n + 2) 0]
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 + 1 = n + 3 by omega,
    show n + 2 + 1 + 0 = n + 3 by omega]
  linarith

end

-- The expansion hypothesis identifies each coefficient by a limit.
section

open Filter Asymptotics
open scoped Topology

namespace OMA.S_oeis_a274600

theorem q12 {c : ℕ → ℝ} (hc : IsExpansion c) (k : ℕ) :
    Tendsto (fun n : ℕ => (4 * (n : ℝ)) ^ k *
      ((A002893 n : ℝ) / ((3 : ℝ) ^ ((2 : ℝ) * n + 3 / 2) / (4 * Real.pi * n)) -
        ∑ j ∈ Finset.range k, c j / (4 * (n : ℝ)) ^ j)) atTop (𝓝 (c k)) := by
  let r : ℕ → ℝ := fun n =>
    (A002893 n : ℝ) / ((3 : ℝ) ^ ((2 : ℝ) * n + 3 / 2) / (4 * Real.pi * n)) -
      ∑ j ∈ Finset.range (k + 1), c j / (4 * (n : ℝ)) ^ j
  have hbig := (isBigO_refl (fun n : ℕ => (4 * (n : ℝ)) ^ k) atTop).mul (hc (k + 1))
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hs : (fun n : ℕ => (4 * (n : ℝ)) ^ k * r n) =O[atTop]
      (fun n : ℕ => (4 : ℝ) ^ k * (n : ℝ)⁻¹) := by
    refine hbig.congr' EventuallyEq.rfl ?_
    filter_upwards [hn] with n hn
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_pow, pow_succ]
    field_simp
  have hz : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hz' : Tendsto (fun n : ℕ => (4 : ℝ) ^ k * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ) ^ k)).mul hz
  have hzero := (isLittleO_one_iff ℝ).mp (hs.trans_isLittleO ((isLittleO_one_iff ℝ).mpr hz'))
  apply (tendsto_congr' ?_).mp (by simpa using hzero.add (tendsto_const_nhds (x := c k)))
  filter_upwards [hn] with n hn
  dsimp [r]
  rw [Finset.sum_range_succ]
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow : (4 * (n : ℝ)) ^ k ≠ 0 := by positivity
  field_simp
  ring

end OMA.S_oeis_a274600

end

-- A logarithmic Abelian limit identifies the limit of the normalized coefficients.
section

open Filter Topology Set Asymptotics Finset

namespace A274600

theorem q13 :
    Tendsto (fun x : ℝ => -Real.log (1 - x)) (𝓝[<] 1) atTop := by
  apply tendsto_neg_atBot_atTop.comp
  apply Real.tendsto_log_nhdsGT_zero.comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr (mem_Iio.mp hx)

theorem q14 {f : ℕ → ℝ} {l : ℝ}
    (hf : Tendsto (fun n : ℕ => (n + 1 : ℝ) * f (n + 1)) atTop (𝓝 l)) :
    Tendsto (fun x : ℝ => (∑' n : ℕ, f n * x ^ n) / (-Real.log (1 - x)))
      (𝓝[<] 1) (𝓝 l) := by
  have hf' : Tendsto (fun n : ℕ => (n + 1 : ℝ) * f (n + 1) - l) atTop (𝓝 0) := by
    simpa using hf.sub_const l
  have hxs : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have hlog := q13
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear : ∀ᶠ n : ℕ in atTop, ‖(n + 1 : ℝ) * f (n + 1) - l‖ ≤ δ :=
    ((Metric.tendsto_nhds.mp hf') δ hδ).mono fun n hn => by
      simpa [Real.dist_eq] using hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  let e : ℕ → ℝ := fun n => f (n + 1) - l / (n + 1 : ℝ)
  have htail (n : ℕ) (hn : N ≤ n) : ‖e n‖ ≤ δ / (n + 1 : ℝ) := by
    have hn' : 0 < (n + 1 : ℝ) := by positivity
    rw [le_div_iff₀ hn', ← Real.norm_of_nonneg hn'.le, ← norm_mul]
    suffices heq : e n * (n + 1 : ℝ) = (n + 1 : ℝ) * f (n + 1) - l by rw [heq]; exact hN n hn
    change (f (n+1) - l / (n + 1 : ℝ)) * (n + 1) = (n + 1 : ℝ) * f (n+1) - l
    field_simp
  let M : ℝ := ‖f 0‖ + ∑ n ∈ range N, ‖e n‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlarge : ∀ᶠ x : ℝ in 𝓝[<] 1, M / δ < -Real.log (1 - x) :=
    hlog (eventually_gt_atTop _)
  filter_upwards [hxs, hlarge] with x hx hxl
  have hlogpos : 0 < -Real.log (1 - x) :=
    neg_pos.mpr (Real.log_neg (by linarith [hx.2]) (by linarith [hx.1]))
  let g : ℕ → ℝ := fun n => x ^ (n + 1) / (n + 1 : ℝ)
  have hg : HasSum g (-Real.log (1 - x)) := by
    simpa [g, Nat.cast_add] using Real.hasSum_pow_div_log_of_abs_lt_one
      (by simpa [abs_of_pos hx.1] using hx.2)
  have hg0 (n) : 0 ≤ g n := by dsimp [g]; exact div_nonneg (pow_nonneg hx.1.le _) (by positivity)
  have hbound (n : ℕ) (hn : N ≤ n) : ‖e n * x ^ (n + 1)‖ ≤ δ * g n := by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
    calc
      _ ≤ (δ / (n + 1 : ℝ)) * x ^ (n + 1) := mul_le_mul_of_nonneg_right (htail n hn) (pow_nonneg hx.1.le _)
      _ = _ := by dsimp [g]; ring
  have he : Summable (fun n => e n * x ^ (n + 1)) :=
    (hg.summable.mul_left δ).of_norm_bounded_eventually_nat
      (eventually_atTop.mpr ⟨N, hbound⟩)
  have hsum : ∑' n, ‖e (n + N) * x ^ (n + N + 1)‖ ≤ δ * (-Real.log (1 - x)) := by
    have h1 := Summable.tsum_le_tsum (fun n => hbound (n + N) (by omega))
      (by
        apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => hbound (n + N) (by omega))
          ((hg.summable.mul_left δ).comp_injective (add_left_injective N)))
      ((hg.summable.mul_left δ).comp_injective (add_left_injective N))
    apply h1.trans
    rw [← (hg.mul_left δ).tsum_eq, ← (hg.summable.mul_left δ).sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (sum_nonneg fun n _ => mul_nonneg hδ.le (hg0 n))
  have hfin : ‖∑ n ∈ range N, e n * x ^ (n + 1)‖ ≤ ∑ n ∈ range N, ‖e n‖ := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro n _
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx.1.le _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have hrem : ‖f 0 + ∑' n, e n * x ^ (n + 1)‖ ≤ M + δ * (-Real.log (1 - x)) := by
    have hn : Summable (fun n => ‖e (n + N) * x ^ (n + N + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbound (n + N) (by omega))
        ((hg.summable.mul_left δ).comp_injective (add_left_injective N))
    rw [← he.sum_add_tsum_nat_add N, ← add_assoc]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add_right hfin _))
      ((norm_tsum_le_tsum_norm hn).trans hsum))
  have hf_eq (n : ℕ) : f (n + 1) * x ^ (n + 1) = e n * x ^ (n + 1) + l * g n := by
    dsimp [e, g]; ring
  have hfx : Summable (fun n : ℕ => f n * x ^ n) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hf_eq]
    exact he.add (hg.summable.mul_left l)
  rw [Real.dist_eq, sub_zero, abs_norm, ← hfx.sum_add_tsum_nat_add 1]
  simp only [sum_range_one, pow_zero, mul_one, hf_eq]
  rw [he.tsum_add (hg.summable.mul_left l), (hg.mul_left l).tsum_eq, ← add_assoc,
    add_div, mul_div_cancel_right₀ _ hlogpos.ne', add_sub_cancel_right, norm_div,
    Real.norm_of_nonneg hlogpos.le, div_lt_iff₀ hlogpos]
  apply hrem.trans_lt
  have hlt : M < δ * (-Real.log (1 - x)) := by linarith [(div_lt_iff₀ hδ).mp hxl]
  dsimp [δ] at *
  linarith

end A274600

end

section

open Filter Topology FormalMultilinearSeries Finset
open scoped PowerSeries

namespace A274600

section q15

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

noncomputable def q15 (f : 𝕜 → 𝕜) : 𝕜⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : 𝕜)

@[simp] theorem coeff_Taylor (f : 𝕜 → 𝕜) (n : ℕ) :
    PowerSeries.coeff n (q15 f) = iteratedDeriv n f 0 / (n.factorial : 𝕜) :=
  PowerSeries.coeff_mk n _

theorem q16 {f g : 𝕜 → 𝕜} (h : f =ᶠ[𝓝 0] g) :
    q15 f = q15 g := by
  ext n
  simp [h.iteratedDeriv_eq n]

theorem q17 [CompleteSpace 𝕜] [CharZero 𝕜] {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    q15 (fun x => f x * g x) = q15 f * q15 g := by
  ext n
  rw [coeff_Taylor, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    show (∑ p ∈ HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (q15 f) * PowerSeries.coeff p.2 (q15 g)) =
      ∑ i ∈ range (n + 1), PowerSeries.coeff i (q15 f) * PowerSeries.coeff (n-i) (q15 g)
      from Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : (n.choose i : 𝕜) * (i.factorial : 𝕜) * ((n-i).factorial : 𝕜) =
      (n.factorial : 𝕜) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  simp only [coeff_Taylor]
  field_simp [Nat.factorial_ne_zero]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hchoose

theorem q18 [CompleteSpace 𝕜] {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    q15 (fun x => f x + g x) = q15 f + q15 g := by
  ext n
  simp [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem q19 [CompleteSpace 𝕜] {f g : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) :
    q15 (fun x => f x - g x) = q15 f - q15 g := by
  ext n
  simp [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem q20 (c : 𝕜) : q15 (fun _ : 𝕜 => c) = PowerSeries.C c := by
  ext n
  cases n <;> simp [iteratedDeriv_succ', PowerSeries.coeff_C]

theorem q21 [CharZero 𝕜] : q15 (fun x : 𝕜 => x) = PowerSeries.X := by
  ext n
  simp only [coeff_Taylor, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split <;> simp_all

theorem q22 [CharZero 𝕜] (f : 𝕜 → 𝕜) : q15 (deriv f) = PowerSeries.derivative 𝕜 (q15 f) := by
  ext n
  simp only [coeff_Taylor, PowerSeries.coeff_derivative, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero, Nat.cast_add_one_ne_zero]

theorem q23 [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} {a : ℕ → 𝕜}
    (h : HasFPowerSeriesAt f (ofScalars 𝕜 a) 0) : q15 f = PowerSeries.mk a := by
  ext n
  obtain ⟨r, hr⟩ := h
  have heq := hr.factorial_smul (1 : 𝕜) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at heq
  rw [coeff_Taylor, PowerSeries.coeff_mk, ← heq]
  simp only [ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

theorem q24 [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} (h : AnalyticAt 𝕜 f 0) :
    HasFPowerSeriesAt f (ofScalars 𝕜 fun n => PowerSeries.coeff n (q15 f)) 0 := by
  obtain ⟨p, hp⟩ := h
  have hform : ofScalars 𝕜 p.coeff = p := by
    ext n
    rw [ofScalars, _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [p.apply_eq_prod_smul_coeff]
    simp [mul_comm]
  have ht := q23 (hform ▸ hp)
  simpa [ht, hform] using hp

end q15

end A274600

end

-- The recurrence for the differentiated series gives summable coefficient differences.
section

open Finset Filter Topology

namespace A274600

private theorem q25 (a b : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable a) (m : ℕ) :
    (∑ n ∈ range m, ∑ p ∈ antidiagonal n, a p.1 * b p.2) ≤
      (∑' i, a i) * (∑ j ∈ range m, b j) := by
  let B : ℕ → ℝ := (↑(range m) : Set ℕ).indicator b
  have hB : Summable B := summable_of_ne_finset_zero (s := range m) fun _ h =>
    Set.indicator_of_notMem h _
  have hsum : (∑' j, B j) = ∑ j ∈ range m, b j := by
    rw [tsum_eq_sum (s := range m) (fun i hi => Set.indicator_of_notMem hi _)]
    exact sum_congr rfl (fun i hi => Set.indicator_of_mem hi _)
  have heq (n : ℕ) (hn : n ∈ range m) :
      (∑ p ∈ antidiagonal n, a p.1 * b p.2) =
        (∑ p ∈ antidiagonal n, a p.1 * B p.2) := by
    apply sum_congr rfl
    intro p hp
    have hp' := mem_antidiagonal.mp hp
    have hb' : p.2 ∈ range m := mem_range.mpr (by have := mem_range.mp hn; omega)
    rw [show B p.2 = b p.2 from Set.indicator_of_mem (show p.2 ∈ (↑(range m) : Set ℕ) from hb') _]
  rw [sum_congr rfl heq, ← hsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (by simpa [Real.norm_of_nonneg (ha0 _)] using ha)
      (by
        have hB0 : ∀ i, 0 ≤ B i := fun i => Set.indicator_nonneg (fun _ _ => hb0 _) _
        simpa only [Real.norm_of_nonneg (hB0 _)] using hB)]
  refine Summable.sum_le_tsum _ (fun n _ => ?_) ?_
  · exact sum_nonneg fun p _ => mul_nonneg (ha0 _) (Set.indicator_nonneg (fun _ _ => hb0 _) _)
  · apply summable_sum_mul_antidiagonal_of_summable_norm'
    · simpa only [Real.norm_of_nonneg (ha0 _)] using ha
    · exact ha
    · have hB0 : ∀ i, 0 ≤ B i := fun i => Set.indicator_nonneg (fun _ _ => hb0 _) _
      simpa only [Real.norm_of_nonneg (hB0 _)] using hB
    · exact hB

theorem q26 {𝕜 : Type*} [RCLike 𝕜] (a b f : ℕ → 𝕜)
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hrec : ∀ n : ℕ, (n + 1 : 𝕜) * (((n+1 : ℕ) : 𝕜) * f (n+1) - (n : 𝕜) * f n) =
      ∑ p ∈ antidiagonal n, (a p.1 * (((p.2+1 : ℕ) : 𝕜) * f (p.2+1) - (p.2 : 𝕜) * f p.2) +
        b p.1 * f p.2)) :
    ∃ l : 𝕜, Tendsto (fun n : ℕ => (n : 𝕜) * f n) atTop (𝓝 l) := by
  let d : ℕ → 𝕜 := fun n => n * f n
  let u : ℕ → 𝕜 := fun n => d (n+1) - d n
  let U : ℕ → ℝ := fun m => ∑ i ∈ range m, ‖u i‖
  let A : ℝ := ∑' i, ‖a i‖
  let B : ℝ := ∑' i, ‖b i‖
  have hA : 0 ≤ A := tsum_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hU (m : ℕ) : 0 ≤ U m := sum_nonneg fun _ _ => norm_nonneg _
  have htel (n : ℕ) : ∑ i ∈ range n, u i = d n := by
    simpa [u, d] using sum_range_sub d n
  have hdn {n m : ℕ} (hn : n ≤ m) : ‖d n‖ ≤ U m := by
    rw [← htel]
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun _ _ _ => norm_nonneg _))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (A + B) + 1)
  have hN0 : 0 < (N : ℝ) := by linarith
  have hNpos : 0 < N := by exact_mod_cast hN0
  let v : ℕ → ℝ := fun j => ‖f j‖ / (j + 1)
  have hv0 (j : ℕ) : 0 ≤ v j := by dsimp [v]; positivity
  have hv (m : ℕ) (hm : N ≤ m) :
      (∑ j ∈ range m, v j) ≤ (∑ j ∈ range N, v j) + U m / N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [sum_range_add]
    apply add_le_add_right
    calc
      (∑ j ∈ range k, v (N+j)) ≤
          ∑ j ∈ range k, U (N+k) * ((↑(N+j) : ℝ)⁻¹ - ((↑(N+j) : ℝ)+1)⁻¹) := by
        apply sum_le_sum
        intro j hj
        have hjm : N+j ≤ N+k := Nat.add_le_add_left (Nat.le_of_lt (mem_range.mp hj)) N
        have hjp : 0 < (↑(N+j) : ℝ) := by exact_mod_cast (show 0 < N+j by omega)
        have hjd := hdn hjm
        simp only [d, norm_mul, RCLike.norm_natCast] at hjd
        dsimp [v]
        rw [div_le_iff₀ (by positivity : (0:ℝ)<(↑(N+j):ℝ)+1)]
        have heq : (U (N+k) * ((↑(N+j) : ℝ)⁻¹ - ((↑(N+j) : ℝ)+1)⁻¹)) *
            ((↑(N+j) : ℝ)+1) = U (N+k) / ↑(N+j) := by
          field_simp
          ring
        rw [heq, le_div_iff₀ hjp]
        simpa [mul_comm] using hjd
      _ = U (N+k) * ((N : ℝ)⁻¹ - ((↑(N+k) : ℝ))⁻¹) := by
        rw [← mul_sum]
        congr 1
        have ht := sum_range_sub (fun j : ℕ => -((↑(N+j) : ℝ))⁻¹) k
        simpa [Nat.cast_add, add_assoc, sub_eq_add_neg, add_comm, add_left_comm] using ht
      _ ≤ U (N+k) / N := by
        rw [div_eq_mul_inv]
        gcongr
        exact sub_le_self _ (by positivity)
  let av : ℕ → ℝ := fun n => ∑ p ∈ antidiagonal n, ‖a p.1‖ * ‖u p.2‖
  let bv : ℕ → ℝ := fun n => ∑ p ∈ antidiagonal n, ‖b p.1‖ * v p.2
  have hav (n : ℕ) : 0 ≤ av n := sum_nonneg fun _ _ => by positivity
  have hbv (n : ℕ) : 0 ≤ bv n := sum_nonneg fun _ _ => by dsimp [v]; positivity
  have hu (n : ℕ) (hn : N ≤ n) : ‖u n‖ ≤ av n / (N : ℝ) + bv n := by
    have hpos : 0 < (n + 1 : ℝ) := by positivity
    have h := congrArg norm (hrec n)
    have h' : (n+1 : ℝ) * ‖u n‖ ≤
        ∑ p ∈ antidiagonal n, (‖a p.1‖ * ‖u p.2‖ + ‖b p.1‖ * ‖f p.2‖) := by
      rw [← Nat.cast_add_one, norm_mul, RCLike.norm_natCast] at h
      change (↑(n+1) : ℝ) * ‖u n‖ = _ at h
      rw [← Nat.cast_add_one, h]
      exact (norm_sum_le _ _).trans (sum_le_sum fun p _ => by
        simpa [u, d, norm_mul] using
          (norm_add_le (a p.1 * u p.2) (b p.1 * f p.2)))
    calc
      ‖u n‖ ≤ (∑ p ∈ antidiagonal n,
          (‖a p.1‖ * ‖u p.2‖ + ‖b p.1‖ * ‖f p.2‖)) / (n+1 : ℝ) :=
        (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using h')
      _ ≤ av n / (N : ℝ) + bv n := by
        rw [sum_add_distrib, add_div]
        apply add_le_add
        · exact div_le_div_of_nonneg_left (hav n) hN0 (by exact_mod_cast (show N ≤ n+1 by omega))
        · rw [sum_div]
          apply sum_le_sum
          intro p hp
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          dsimp [v]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (by have := mem_antidiagonal.mp hp; exact_mod_cast (show p.2+1 ≤ n+1 by omega))
  have hmajor (m : ℕ) (hm : N ≤ m) :
      U m ≤ U N + (A * U m) / N + B * ((∑ j ∈ range N, v j) + U m / N) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have ht : (∑ j ∈ range k, ‖u (N+j)‖) ≤
        (∑ j ∈ range k, (av (N+j) / (N : ℝ) + bv (N+j))) :=
      sum_le_sum fun j _ => hu _ (by omega)
    have htail : (∑ j ∈ range k, (av (N+j) / (N : ℝ) + bv (N+j))) ≤
        (∑ j ∈ range m, (av j / (N : ℝ) + bv j)) := by
      rw [hk, sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ =>
        add_nonneg (div_nonneg (hav _) hN0.le) (hbv _))
    have hs : U m ≤ U N + ∑ j ∈ range m, (av j / (N : ℝ) + bv j) := by
      have h := add_le_add_right (ht.trans htail) (U N)
      change (∑ i ∈ range m, ‖u i‖) ≤ _
      rw [hk, sum_range_add]
      simpa only [hk] using h
    refine hs.trans ?_
    rw [sum_add_distrib, ← sum_div, add_assoc]
    apply add_le_add_right
    exact add_le_add
      (div_le_div_of_nonneg_right (q25 _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ha m) hN0.le)
      ((q25 _ _ (fun _ => norm_nonneg _) hv0 hb m).trans
        (mul_le_mul_of_nonneg_left (hv m hm) hB))
  have hfactor : (A+B) / (N : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hN0]; linarith
  have hbounded (m : ℕ) : U m ≤ 2 * (U N + B * (∑ j ∈ range N, v j)) := by
    by_cases hm : N ≤ m
    · have h := hmajor m hm
      have hmul := mul_le_mul_of_nonneg_right hfactor (hU m)
      linarith only [h, hmul, show (A+B) / (N : ℝ) * U m = A * U m / (N : ℝ) + B * (U m / N) by ring,
        mul_add B (∑ j ∈ range N, v j) (U m / N)]
    · have hp : U m ≤ U N :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _
      have := mul_nonneg hB (sum_nonneg (s := range N) fun j _ => hv0 j)
      linarith [hU N]
  have hs : Summable fun n => ‖u n‖ :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hbounded
  refine ⟨∑' n, u n, ?_⟩
  simpa only [htel, d] using hs.of_norm.hasSum.tendsto_sum_nat

end A274600

end

-- Stirling gives the logarithmic asymptotic of the hypergeometric kernel.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries

namespace A274600

noncomputable def q27 (n : ℕ) : ℝ :=
  ((3*n).factorial : ℝ) / (27^n * (n.factorial : ℝ)^3)

theorem q28 (n : ℕ) :
    ((n : ℝ) + 1)^2 * q27 (n + 1) =
      ((n : ℝ) + 1/3) * ((n : ℝ) + 2/3) * q27 n := by
  unfold q27
  rw [show 3*(n+1) = 3*n+1+1+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (27 : ℝ)]
  field_simp
  ring

theorem q29 (n : ℕ) : 0 ≤ q27 n := by unfold q27; positivity

theorem q30 (n : ℕ) : q27 n ≤ 1 := by
  induction n with
  | zero => norm_num [q27]
  | succ n ih =>
    have hp : 0 < ((n : ℝ) + 1)^2 := by positivity
    rw [← mul_le_mul_iff_right₀ hp, q28]
    calc
      _ ≤ ((n : ℝ) + 1/3) * ((n : ℝ) + 2/3) * 1 :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem q31 :
    Tendsto (fun n : ℕ => (n : ℝ) * q27 n) atTop
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
  have h3 : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hlim := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp h3).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 3) (pow_ne_zero 3 hp.ne')
  have ht := (tendsto_const_nhds (x := Real.sqrt 3 / 2)).mul hlim
  have ht' : Tendsto (fun n : ℕ => (Real.sqrt 3 / 2) *
      (Stirling.stirlingSeq (3*n) / Stirling.stirlingSeq n ^ 3)) atTop
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
    have heq : Real.sqrt 3 / 2 * (Real.sqrt Real.pi / Real.sqrt Real.pi ^ 3) =
        Real.sqrt 3 / (2 * Real.pi) := by
      rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
      field_simp
    simpa [Function.comp_def, heq] using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * (n : ℝ) by positivity)
  have hsqrt : Real.sqrt (2 * (↑(3*n) : ℝ)) = Real.sqrt 3 * Real.sqrt (2 * n) := by
    push_cast
    rw [show 2 * (3 * (n : ℝ)) = 3 * (2*n) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hpow : ((↑(3*n) : ℝ) / Real.exp 1) ^ (3*n) =
      27^n * ((((n : ℝ) / Real.exp 1)^n) ^ 3) := by
    push_cast
    rw [show 3 * (n : ℝ) / Real.exp 1 = 3 * ((n : ℝ) / Real.exp 1) by ring,
      Nat.mul_comm 3 n, pow_mul, mul_pow, mul_pow, ← pow_mul (3 : ℝ), Nat.mul_comm n 3, pow_mul (3 : ℝ)]
    norm_num
  simp only [Stirling.stirlingSeq, q27, hsqrt, hpow]
  have hs2 : 0 < Real.sqrt (2 * (n : ℝ)) := by positivity
  let u := ((n : ℝ) / Real.exp 1)^n
  have hu : 0 < u := by dsimp [u]; positivity
  change Real.sqrt 3 / 2 * (↑(3*n).factorial / (Real.sqrt 3 * Real.sqrt (2*n) * (27^n * u^3)) /
    (↑n.factorial / (Real.sqrt (2*n) * u))^3) = ↑n * (↑(3*n).factorial / (27^n * ↑n.factorial^3))
  field_simp
  nlinarith only [hsq]

noncomputable def q32 (z : ℂ) : ℂ :=
  ofScalarsSum (𝕜 := ℂ) (fun n => (q27 n : ℂ)) z

noncomputable def q33 (x : ℝ) : ℝ := ∑' n, q27 n * x^n

theorem q34 (x : ℝ) : q32 x = (q33 x : ℂ) := by
  rw [q32, ofScalars_sum_eq, q33, Complex.ofReal_tsum]
  simp [smul_eq_mul]

theorem q35 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a : ℕ → 𝕜} {C : ℝ} (h : ∀ n, ‖a n‖ ≤ C) :
    1 ≤ (ofScalars 𝕜 a).radius := by
  simpa using (ofScalars 𝕜 a).le_radius_of_bound C (r := 1) (by
    intro n
    simpa [ofScalars_norm] using h n)

theorem q36 : 1 ≤ (ofScalars ℂ fun n => (q27 n : ℂ)).radius :=
  q35 (fun n => by
    simpa [Real.norm_of_nonneg (q29 n)] using q30 n)

theorem q37 :
    HasFPowerSeriesAt q32 (ofScalars ℂ (fun n => (q27 n : ℂ))) 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := ofScalars ℂ (fun n => (q27 n : ℂ))
  have hpos : 0 < p.radius := zero_lt_one.trans_le q36
  exact (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt

theorem q38 : AnalyticOnNhd ℂ q32 (Metric.ball 0 1) := by
  intro z hz
  apply FormalMultilinearSeries.analyticOnNhd
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [Metric.mem_eball, edist_zero_right]
  exact (by rw [← ofReal_norm, ENNReal.ofReal_lt_one]; exact hz' : ‖z‖ₑ < (1 : ENNReal)).trans_le q36

theorem q39 :
    Tendsto (fun x : ℝ => q33 x / (-Real.log (1 - x))) (𝓝[<] 1)
      (𝓝 (Real.sqrt 3 / (2 * Real.pi))) :=
  q14 (by
    simpa [Function.comp_def, Nat.cast_add_one] using q31.comp (tendsto_add_atTop_nat 1))

theorem q40 : q32 0 = 1 := by simp [q32, q27]

private theorem q41 :
    let p := PowerSeries.mk fun n => (q27 n : ℂ)
    let D := PowerSeries.derivative ℂ
    D (X * (1 - X) * D p) - C (2/9) * p = 0 := by
  dsimp
  ext n
  rw [map_sub, map_zero, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  rw [show X * (1 - X) * PowerSeries.derivative ℂ (PowerSeries.mk (fun n => (q27 n : ℂ))) =
      X * ((1 - X) * PowerSeries.derivative ℂ (PowerSeries.mk (fun n => (q27 n : ℂ)))) by ring,
      PowerSeries.coeff_succ_X_mul, sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative]
  have heq : (PowerSeries.coeff n) (X * PowerSeries.derivative ℂ
      (PowerSeries.mk fun n => (q27 n : ℂ))) = (n : ℂ) * q27 n := by
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]
  rw [heq]
  simp only [PowerSeries.coeff_mk]
  have h : ((n : ℂ) + 1)^2 * (q27 (n+1) : ℂ) =
      ((n : ℂ) + 1/3) * ((n : ℂ) + 2/3) * (q27 n : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using congrArg Complex.ofReal (q28 n)
  linear_combination h

theorem q42 :
    ∀ᶠ z : ℂ in 𝓝 0, z * (1-z) * deriv (deriv q32) z +
      (1-2*z) * deriv q32 z - (2/9) * q32 z = 0 := by
  have hh := q37.analyticAt
  let f : ℂ → ℂ := fun z => z * (1-z) * deriv q32 z
  let g : ℂ → ℂ := fun z => deriv f z - (2/9) * q32 z
  have hprod : AnalyticAt ℂ (fun z : ℂ => z*(1-z)) 0 := by fun_prop
  have hsub : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
  have hf : AnalyticAt ℂ f 0 := hprod.mul hh.deriv
  have hHg : AnalyticAt ℂ (fun z : ℂ => (2/9) * q32 z) 0 := analyticAt_const.mul hh
  have hg : AnalyticAt ℂ g 0 := hf.deriv.sub hHg
  have ht : q15 g = 0 := by
    have h1 : q15 (fun z : ℂ => z * (1-z)) = X * (1-X) := by
      rw [q17 (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z) 0) hsub, q21,
        q19 (by fun_prop : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0)
          (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z) 0), q21, q20, map_one]
    change q15 (fun z => deriv f z - (fun w => (2/9) * q32 w) z) = 0
    rw [q19 hf.deriv hHg, q17 (by fun_prop : AnalyticAt ℂ (fun _ : ℂ => (2/9 : ℂ)) 0) hh,
      q20, q22, show q15 f = X * (1-X) * PowerSeries.derivative ℂ (q15 q32) by
        dsimp [f]
        rw [q17 hprod hh.deriv, h1, q22],
      q23 q37]
    exact q41
  have h := hasFPowerSeriesAt_iff.mp (q24 hg)
  filter_upwards [h, hh.eventually_analyticAt] with z hz hz'
  have hgz : g z = 0 := by simpa [ht] using hz.tsum_eq.symm
  have hz1 := hz'.deriv.differentiableAt
  have hdf : deriv f z = z*(1-z)*deriv (deriv q32) z + (1-2*z)*deriv q32 z := by
    dsimp [f]
    rw [deriv_fun_mul (by fun_prop) hz1, deriv_fun_mul (by fun_prop) (by fun_prop),
      deriv_fun_sub (by fun_prop) (by fun_prop)]
    simp
    ring
  simpa [g, hdf] using hgz

end A274600

end

-- Two substitutions in the hypergeometric equation give the q46 equations.
section

open Filter Topology Set

namespace A274600

theorem q43 {q v q4 q₁ v₁ : ℂ → ℂ} {x q₂ v₂ : ℂ}
    (hq : ∀ᶠ z in 𝓝 x, HasDerivAt q (q₁ z) z)
    (hv : ∀ᶠ z in 𝓝 x, HasDerivAt v (v₁ z) z)
    (hq' : HasDerivAt q₁ q₂ x) (hv' : HasDerivAt v₁ v₂ x)
    (hH : AnalyticAt ℂ q4 (v x)) :
    deriv (fun z => q z * q4 (v z)) x =
      q₁ x * q4 (v x) + q x * (deriv q4 (v x) * v₁ x) ∧
    deriv (deriv (fun z => q z * q4 (v z))) x =
      q₂*q4 (v x) + (2*q₁ x*v₁ x + q x*v₂)*deriv q4 (v x) +
        q x*(v₁ x)^2*deriv (deriv q4) (v x) := by
  have hq0 := hq.self_of_nhds
  have hv0 := hv.self_of_nhds
  have hHV := hH.differentiableAt.hasDerivAt.comp x hv0
  have hDV := hH.deriv.differentiableAt.hasDerivAt.comp x hv0
  have hall : deriv (fun z => q z * q4 (v z)) =ᶠ[𝓝 x]
      (fun z => q₁ z * q4 (v z) + q z * (deriv q4 (v z) * v₁ z)) := by
    have hH' := hv0.continuousAt hH.eventually_analyticAt
    filter_upwards [hq, hv, hH'] with z hqz hvz hHz
    have hh := hqz.mul (hHz.differentiableAt.hasDerivAt.comp z hvz)
    exact hh.deriv
  refine ⟨hall.self_of_nhds, ?_⟩
  rw [hall.deriv_eq]
  have h := (hq'.mul hHV).add (hq0.mul (hDV.mul hv'))
  erw [h.deriv]
  simp [Function.comp_def]
  ring

noncomputable def q44 (z : ℂ) : ℂ :=
  27*z^2*(1-z)/(1-3*z)^3

noncomputable def q45 (z : ℂ) : ℂ := 1/(1-3*z)

noncomputable def q46 (z : ℂ) : ℂ :=
  q45 z * q32 (q44 z)

private theorem q47 {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt q45 (3/(1-3*z)^2) z := by
  unfold q45
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  convert (hasDerivAt_const z (1:ℂ)).div hl hz using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem q48 {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt (fun w : ℂ => 3/(1-3*w)^2) (18/(1-3*z)^3) z := by
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  convert (hasDerivAt_const z (3:ℂ)).div (hl.pow 2) (pow_ne_zero 2 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem q49 {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt q44 (54*z/(1-3*z)^4) z := by
  unfold q44
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  have hn := (((hasDerivAt_id z).pow 2).const_mul (27:ℂ)).mul
    ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z))
  convert hn.div (hl.pow 3) (pow_ne_zero 3 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem q50 {z : ℂ} (hz : 1-3*z ≠ 0) :
    HasDerivAt (fun w : ℂ => 54*w/(1-3*w)^4) (54*(1+9*z)/(1-3*z)^5) z := by
  have hl := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (3:ℂ))
  have hn := (hasDerivAt_id z).const_mul (54:ℂ)
  convert hn.div (hl.pow 4) (pow_ne_zero 4 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

theorem q51 : q44 0 = 0 := by simp [q44]

theorem q52 {z : ℂ} (hz : 1-3*z ≠ 0) :
    AnalyticAt ℂ q44 z := by
  unfold q44
  fun_prop (disch := positivity)

theorem q53 {z : ℂ} (hz : 1-3*z ≠ 0)
    (hv : q44 z ∈ Metric.ball 0 1) : AnalyticAt ℂ q46 z := by
  have hq : AnalyticAt ℂ q45 z := by unfold q45; fun_prop
  exact hq.mul ((q38 _ hv).comp (q52 hz))

theorem q54 :
    ∀ᶠ z : ℂ in 𝓝 0,
      (z*(1-z)*(1-9*z))*deriv (deriv q46) z +
      (1-20*z+27*z^2)*deriv q46 z + (9*z-3)*q46 z = 0 := by
  have hden : ∀ᶠ z : ℂ in 𝓝 0, 1-3*z ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => 1-3*z) 0 by fun_prop).eventually_ne
      (by norm_num : (1-3*(0:ℂ)) ≠ 0)
  have ha := q52 (by norm_num : 1-3*(0:ℂ) ≠ 0)
  have hcont : Tendsto q44 (𝓝 0) (𝓝 0) := by
    simpa [q51] using ha.continuousAt.tendsto
  have hODE := hcont q42
  have hball := hcont (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1))
  filter_upwards [hden, hODE, hball] with z hz hODEz hzball
  have hzd : ∀ᶠ w : ℂ in 𝓝 z, 1-3*w ≠ 0 :=
    (show ContinuousAt (fun w : ℂ => 1-3*w) z by fun_prop).eventually_ne hz
  obtain ⟨h1,h2⟩ := q43 (hzd.mono fun _ => q47)
    (hzd.mono fun _ => q49) (q48 hz) (q50 hz) (q38 _ hzball)
  change deriv q46 z = _ at h1
  change deriv (deriv q46) z = _ at h2
  rw [h1,h2]
  unfold q46
  have heq : (z*(1-z)*(1-9*z))*(
      (18/(1-3*z)^3)*q32 (q44 z) +
      (2*(3/(1-3*z)^2)*(54*z/(1-3*z)^4) + q45 z*(54*(1+9*z)/(1-3*z)^5))*
        deriv q32 (q44 z) +
      q45 z*(54*z/(1-3*z)^4)^2*deriv (deriv q32) (q44 z)) +
      (1-20*z+27*z^2)*((3/(1-3*z)^2)*q32 (q44 z) +
        q45 z*(deriv q32 (q44 z)*(54*z/(1-3*z)^4))) +
      (9*z-3)*(q45 z * q32 (q44 z)) =
      (108*z/(1-3*z)^3) * (q44 z*(1-q44 z)*
        deriv (deriv q32) (q44 z) + (1-2*q44 z)*
        deriv q32 (q44 z) - (2/9)*q32 (q44 z)) := by
    generalize q32 (q44 z) = a
    generalize deriv q32 (q44 z) = b
    generalize deriv (deriv q32) (q44 z) = c
    unfold q44 q45
    generalize hd : 1-3*z = d at hz ⊢
    field_simp [hz]
    rw [← hd]
    ring
  change _ * _ + _ * _ - _ * _ = 0 at hODEz
  rw [heq, hODEz, mul_zero]

noncomputable def q55 (y : ℂ) : ℂ :=
  y*(9-y)^2/(y+3)^3

noncomputable def q56 (y : ℂ) : ℂ := 1/(y+3)

noncomputable def q57 (y : ℂ) : ℂ := q56 y * q32 (q55 y)

theorem q58 : q55 9 = 0 := by norm_num [q55]

private theorem q59 {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt q56 (-1/(z+3)^2) z := by
  unfold q56
  convert (hasDerivAt_const z (1:ℂ)).div ((hasDerivAt_id z).add_const 3) hz using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem q60 {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt (fun w : ℂ => -1/(w+3)^2) (2/(z+3)^3) z := by
  convert (hasDerivAt_const z (-1:ℂ)).div (((hasDerivAt_id z).add_const 3).pow 2)
    (pow_ne_zero 2 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem q61 {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt q55 (27*(z-1)*(z-9)/(z+3)^4) z := by
  unfold q55
  have hn := (hasDerivAt_id z).mul
    (((hasDerivAt_const z (9:ℂ)).sub (hasDerivAt_id z)).pow 2)
  convert hn.div (((hasDerivAt_id z).add_const 3).pow 3) (pow_ne_zero 3 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

private theorem q62 {z : ℂ} (hz : z+3 ≠ 0) :
    HasDerivAt (fun w : ℂ => 27*(w-1)*(w-9)/(w+3)^4)
      (-54*(z^2-18*z+33)/(z+3)^5) z := by
  have hi := hasDerivAt_id z
  have hn := ((hi.sub_const 1).const_mul (27:ℂ)).mul (hi.sub_const 9)
  convert hn.div ((hi.add_const 3).pow 4) (pow_ne_zero 4 hz) using 1
  all_goals first | rfl | (dsimp; field_simp [hz]; ring)

theorem q63 {z : ℂ} (hz : z+3 ≠ 0) :
    AnalyticAt ℂ q55 z := by
  unfold q55
  fun_prop (disch := positivity)

theorem q64 {z : ℂ} (hz : z+3 ≠ 0)
    (hv : q55 z ∈ Metric.ball 0 1) : AnalyticAt ℂ q57 z := by
  have hq : AnalyticAt ℂ q56 z := by unfold q56; fun_prop
  exact hq.mul ((q38 _ hv).comp (q63 hz))

theorem q65 :
    ∀ᶠ z : ℂ in 𝓝 9,
      (z*(z-1)*(z-9))*deriv (deriv q57) z +
      (3*z^2-20*z+9)*deriv q57 z + (z-3)*q57 z = 0 := by
  have hden : ∀ᶠ z : ℂ in 𝓝 9, z+3 ≠ 0 :=
    (show ContinuousAt (fun z : ℂ => z+3) 9 by fun_prop).eventually_ne
      (by norm_num : ((9:ℂ)+3) ≠ 0)
  have ha := q63 (by norm_num : (9:ℂ)+3 ≠ 0)
  have hcont : Tendsto q55 (𝓝 9) (𝓝 0) := by
    simpa [q58] using ha.continuousAt.tendsto
  have hODE := hcont q42
  have hball := hcont (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1))
  filter_upwards [hden, hODE, hball] with z hz hODEz hzball
  have hzd : ∀ᶠ w : ℂ in 𝓝 z, w+3 ≠ 0 :=
    (show ContinuousAt (fun w : ℂ => w+3) z by fun_prop).eventually_ne hz
  obtain ⟨h1,h2⟩ := q43 (hzd.mono fun _ => q59)
    (hzd.mono fun _ => q61) (q60 hz)
    (q62 hz) (q38 _ hzball)
  change deriv q57 z = _ at h1
  change deriv (deriv q57) z = _ at h2
  rw [h1,h2]
  unfold q57
  have heq : (z*(z-1)*(z-9))*(
      (2/(z+3)^3)*q32 (q55 z) +
      (2*(-1/(z+3)^2)*(27*(z-1)*(z-9)/(z+3)^4) +
        q56 z*(-54*(z^2-18*z+33)/(z+3)^5))*deriv q32 (q55 z) +
      q56 z*(27*(z-1)*(z-9)/(z+3)^4)^2*deriv (deriv q32) (q55 z)) +
      (3*z^2-20*z+9)*((-1/(z+3)^2)*q32 (q55 z) +
        q56 z*(deriv q32 (q55 z)*(27*(z-1)*(z-9)/(z+3)^4))) +
      (z-3)*(q56 z * q32 (q55 z)) =
      (27*(z-1)*(z-9)/(z+3)^3) * (q55 z*(1-q55 z)*
        deriv (deriv q32) (q55 z) + (1-2*q55 z)*
        deriv q32 (q55 z) - (2/9)*q32 (q55 z)) := by
    generalize q32 (q55 z) = a
    generalize deriv q32 (q55 z) = b
    generalize deriv (deriv q32) (q55 z) = c
    unfold q55 q56
    field_simp
    ring
  change _ * _ + _ * _ - _ * _ = 0 at hODEz
  rw [heq, hODEz, mul_zero]

end A274600

end

-- The rescaled Borel equation has singular points at zero and one.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries NNReal ENNReal

namespace A274600

noncomputable def q66 : ℝ := Real.log 9

theorem q67 : 0 < q66 := Real.log_pos (by norm_num)

theorem q68 : q66 < 4 := by
  have h : Real.log (3 : ℝ) < 2 := by
    calc
      Real.log 3 < Real.log 4 := Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
      _ < 2 := by have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num); linarith
  unfold q66
  rw [show (9 : ℝ) = 3^2 by norm_num, Real.log_pow]
  norm_num
  linarith

noncomputable def q69 (z : ℂ) : ℂ := Complex.exp (-(q66 : ℂ) * z)

theorem q70 (z : ℂ) : AnalyticAt ℂ q69 z := by unfold q69; fun_prop

theorem q71 : q69 0 = 1 := by simp [q69]

theorem q72 : q69 1 = 1 / 9 := by
  simp only [q69, mul_one]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, q66,
    Real.exp_log (by norm_num : (0:ℝ) < 9)]
  norm_num

theorem q73 (z : ℂ) : HasDerivAt q69 (-(q66 : ℂ) * q69 z) z := by
  have hh : HasDerivAt q69 (q69 z * (-(q66:ℂ))) z := by
    unfold q69
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (-(q66 : ℂ))).cexp
  exact hh.congr_deriv (mul_comm _ _)

theorem q74 (z : ℂ) : deriv q69 z = -(q66 : ℂ) * q69 z := (q73 z).deriv

private theorem q75 {z : ℂ} (hz : |z.im| < 2 * Real.pi)
    (h : Complex.exp z = 1) : z = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have h_im := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at h_im
  rw [h_im, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hz
  have h_n : |(n : ℝ)| < 1 := by
    by_contra! hcontra
    have h := mul_le_mul_of_nonneg_right hcontra (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith
  have hlo : -(1:ℤ) < n := by exact_mod_cast (abs_lt.mp h_n).1
  have hhi : n < (1:ℤ) := by exact_mod_cast (abs_lt.mp h_n).2
  have : n = 0 := by omega
  simp [hn, this]

private theorem q76 {z : ℂ} (hz : ‖z‖ < 3/2) {c : ℂ} (hc : c.im = 0)
    (h : q69 z = q69 c) : z = c := by
  have hsmall : |( -(q66 : ℂ) * z - (-(q66 : ℂ) * c)).im| < 2 * Real.pi := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, add_zero, hc, mul_zero, sub_zero,
      abs_mul, abs_neg, abs_of_pos q67]
    calc
      q66 * |z.im| ≤ q66 * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) q67.le
      _ < 4 * (3/2) := (mul_lt_mul_of_pos_left hz q67).trans
        (mul_lt_mul_of_pos_right q68 (by norm_num))
      _ < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he := q75 hsmall (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp h)
  have hL : (q66 : ℂ) ≠ 0 := by exact_mod_cast q67.ne'
  exact (mul_left_cancel₀ (neg_ne_zero.mpr hL)) (sub_eq_zero.mp he)

noncomputable def q77 (z : ℂ) := (q69 z - 1) * (9 * q69 z - 1)
noncomputable def q78 (z : ℂ) := (q66 : ℂ) * (2 - 10 * q69 z)
noncomputable def q79 (z : ℂ) := (q66 : ℂ)^2 * (1 - 3 * q69 z)

theorem q80 (z : ℂ) : AnalyticAt ℂ q77 z := by
  unfold q77
  apply ((q70 z).sub analyticAt_const).mul
  exact (analyticAt_const.mul (q70 z)).sub analyticAt_const

theorem q81 (z : ℂ) : deriv q77 z = q78 z - 2 * (q66 : ℂ) * q77 z := by
  have h := q73 z
  have hh := (h.sub_const 1).mul ((h.const_mul 9).sub_const 1)
  unfold q77
  erw [hh.deriv]
  unfold q78
  ring

private noncomputable def q82 (z : ℂ) := dslope q69 0 z * (9 * dslope q69 1 z)

private theorem q83 (z : ℂ) : AnalyticAt ℂ q82 z := by
  apply Differentiable.analyticAt
  have h (c : ℂ) : Differentiable ℂ (dslope q69 c) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (univ_mem : (Set.univ : Set ℂ) ∈ 𝓝 c)]
    exact fun x _ => (q70 x).differentiableAt.differentiableWithinAt
  exact (h 0).mul ((h 1).const_mul 9)

private theorem q84 (z : ℂ) (hz : ‖z‖ < 3/2) : q82 z ≠ 0 := by
  have h (c : ℂ) (hc : c.im = 0) : dslope q69 c z ≠ 0 := by
    by_cases hzc : z = c
    · subst z
      rw [dslope_same, q74]
      exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast q67.ne'))
        (Complex.exp_ne_zero _)
    · rw [dslope_of_ne _ hzc, slope_def_field]
      exact div_ne_zero (sub_ne_zero.mpr (fun he => hzc (q76 hz hc he))) (sub_ne_zero.mpr hzc)
  exact mul_ne_zero (h 0 (by simp)) (mul_ne_zero (by norm_num) (h 1 (by simp)))

private theorem q85 (z : ℂ) : q77 z = z * (z-1) * q82 z := by
  have hs (a : ℂ) : (z-a) * dslope q69 a z = q69 z - q69 a := by
    by_cases hza : z = a
    · simp [hza]
    · rw [dslope_of_ne _ hza, slope_def_field]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr hza)
  have h0 := hs 0
  have h1 := hs 1
  rw [sub_zero, q71] at h0
  rw [q72] at h1
  unfold q77 q82
  linear_combination -9 * (q69 z - 1) * h1 - 9 * ((z-1)* dslope q69 1 z) * h0

theorem q86 {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 (3/2))) :
    Summable fun n => ‖PowerSeries.coeff n (q15 f)‖ := by
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 ((5 : ℝ≥0)/4)) :=
    fun z hz => (hf z (Metric.closedBall_subset_ball (by norm_num) hz)).differentiableAt.differentiableWithinAt
  have hs := hd.hasFPowerSeriesOnBall (by norm_num : 0 < (5 : ℝ≥0)/4)
  have ha := q24 hs.analyticAt
  have hsame := ha.eq_formalMultilinearSeries hs.hasFPowerSeriesAt
  have hr := hs.r_le
  rw [← hsame] at hr
  have hsum := (ofScalars ℂ (fun n => PowerSeries.coeff n (q15 f))).summable_norm_mul_pow
    (r := 1) (lt_of_lt_of_le (by exact_mod_cast (show (1:ℝ≥0) < 5/4 by norm_num)) hr)
  simpa using hsum

theorem q87 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hode : ∀ᶠ z in 𝓝 (0 : ℂ), q77 z * deriv (deriv f) z +
      q78 z * deriv f z + q79 z * f z = 0) :
    ∃ lim : ℂ, Tendsto (fun n : ℕ => (n : ℂ) * PowerSeries.coeff n (q15 f)) atTop (𝓝 lim) := by
  let a : ℂ → ℂ := fun z => -z * (2 * (q66 : ℂ) + deriv q82 z / q82 z)
  let b : ℂ → ℂ := fun z => q79 z / q82 z
  let u : ℂ → ℂ := fun z => (1-z) * deriv f z
  have ha : AnalyticOnNhd ℂ a (Metric.ball 0 (3/2)) := by
    intro z hz
    have hk := q84 z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    exact analyticAt_id.neg.mul (analyticAt_const.add ((q83 z).deriv.div (q83 z) hk))
  have hb : AnalyticOnNhd ℂ b (Metric.ball 0 (3/2)) := by
    intro z hz
    have hk := q84 z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    exact ((analyticAt_const.pow 2).mul (analyticAt_const.sub (analyticAt_const.mul (q70 z)))).div
      (q83 z) hk
  have ha0 := ha 0 (Metric.mem_ball_self (by norm_num))
  have hb0 := hb 0 (Metric.mem_ball_self (by norm_num))
  have hu : AnalyticAt ℂ u 0 := (analyticAt_const.sub analyticAt_id).mul hf.deriv
  have hp : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 3/2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0:ℝ) < 3/2)] with z hz
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have heq : (fun z : ℂ => deriv (fun w => w * u w) z) =ᶠ[𝓝 0]
      (fun z => a z * u z + b z * f z) := by
    filter_upwards [hode, hp, hf.eventually_analyticAt] with z hz hz' hzA
    have hk := q84 z hz'
    have hzD := hzA.deriv.differentiableAt
    have h1 : deriv (fun w : ℂ => w * u w) z =
        (1-2*z) * deriv f z + z*(1-z)*deriv (deriv f) z := by
      unfold u
      rw [deriv_fun_mul (by fun_prop) (by fun_prop),
        deriv_fun_mul (by fun_prop) hzD, deriv_fun_sub (by fun_prop) (by fun_prop)]
      simp
      ring
    have h2 : q78 z =
        ((2*z-1)*q82 z + z*(z-1)*deriv q82 z) + 2*(q66 : ℂ)*(z*(z-1)*q82 z) := by
      have hp' := q81 z
      rw [show q77 = fun w => w*(w-1)*q82 w from funext q85] at hp'
      rw [deriv_fun_mul (by fun_prop) (q83 z).differentiableAt,
        deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_sub (by fun_prop) (by fun_prop)] at hp'
      simp at hp'
      linear_combination -hp'
    rw [q85, h2] at hz
    rw [h1]
    dsimp [a, b, u]
    field_simp
    linear_combination -hz
  have he := q16 heq
  have hId : AnalyticAt ℂ (fun z : ℂ => z) 0 := by fun_prop
  have hSub : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
  erw [q22, q17 hId hu, q21, q18 (ha0.mul hu) (hb0.mul hf),
    q17 ha0 hu, q17 hb0 hf] at he
  have huCoeff (n : ℕ) : PowerSeries.coeff n (q15 u) =
      ((n+1 : ℕ) : ℂ) * PowerSeries.coeff (n+1) (q15 f) -
        (n : ℂ) * PowerSeries.coeff n (q15 f) := by
    unfold u
    erw [q17 hSub hf.deriv, q22,
      q19 (analyticAt_const (v := (1:ℂ))) hId, q20, q21, map_one, sub_mul, one_mul,
      map_sub, PowerSeries.coeff_derivative]
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]
  apply q26 (fun n => PowerSeries.coeff n (q15 a))
    (fun n => PowerSeries.coeff n (q15 b)) _ (q86 ha) (q86 hb)
  intro n
  have h := congrArg (PowerSeries.coeff n) he
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, map_add,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← sum_add_distrib] at h
  rw [mul_comm] at h
  simpa only [huCoeff, Nat.cast_succ] using h

end A274600

end

section

open Filter Topology Set Asymptotics

namespace A274600

theorem q88 {v a : ℝ → ℝ} {a0 : ℝ} (k : ℕ)
    (ha : Tendsto a (𝓝[<] 1) (𝓝 a0)) (ha0 : 0 < a0)
    (hv : Tendsto v (𝓝[<] 1) (𝓝[<] 1))
    (heq : ∀ᶠ x : ℝ in 𝓝[<] 1, 1 - v x = (1-x)^k * a x) :
    Tendsto (fun x : ℝ => q33 (v x) / (-Real.log (1-x))) (𝓝[<] 1)
      (𝓝 (Real.sqrt 3 / (2 * Real.pi) * k)) := by
  have hapos : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < a x := ha.eventually_const_lt ha0
  have hx : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hlog := (Real.continuousAt_log ha0.ne').tendsto.comp ha
  have hquot : Tendsto (fun x : ℝ => Real.log (a x) / Real.log (1-x)) (𝓝[<] 1) (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp q13
    have h := hlog.mul hinv.neg
    simpa [Function.comp_def, ← div_eq_mul_inv] using h
  have hp : Tendsto (fun x : ℝ => (-Real.log (1-v x)) / (-Real.log (1-x))) (𝓝[<] 1) (𝓝 (k:ℝ)) := by
    apply (show Tendsto (fun x : ℝ => (k:ℝ) + Real.log (a x) / Real.log (1-x)) _ _ from
      by simpa using tendsto_const_nhds.add hquot).congr'
    filter_upwards [heq, hapos, hx] with x hxv hax hxx
    have hp : 0 < 1-x := sub_pos.mpr hxx.2
    have hne : Real.log (1-x) ≠ 0 := (Real.log_neg hp (by linarith [hxx.1])).ne
    rw [hxv, Real.log_mul (pow_ne_zero _ hp.ne') hax.ne', Real.log_pow, neg_div_neg_eq]
    field_simp
  have h := (q39.comp hv).mul hp
  apply h.congr'
  have hv' : ∀ᶠ x in 𝓝[<] (1:ℝ), v x ∈ Ioo (0:ℝ) 1 :=
    hv (Ioo_mem_nhdsLT (by norm_num))
  filter_upwards [hv'] with x hvx
  have hn : -Real.log (1-v x) ≠ 0 := (neg_pos.mpr
    (Real.log_neg (by linarith [hvx.2]) (by linarith [hvx.1]))).ne'
  dsimp
  rw [← mul_div_assoc, div_mul_cancel₀ _ hn]

noncomputable def q89 (x : ℝ) : ℝ := 27*x^2*(1-x)/(1-3*x)^3
noncomputable def q90 (x : ℝ) : ℝ := (1/(1-3*x)) * q33 (q89 x)

theorem q91 (x : ℝ) : q46 x = (q90 x : ℂ) := by
  have hv : q44 (x:ℂ) = (q89 x : ℂ) := by
    simp [q44, q89]
  simp [q46, q45, q90, hv, q34]

theorem q92 (x : ℝ) (hx : 1-3*x ≠ 0) :
    1-q89 x = (1-9*x)/(1-3*x)^3 := by
  unfold q89
  generalize hd : 1-3*x = d at hx ⊢
  field_simp [hx]
  rw [← hd]
  ring

theorem q93 {x : ℝ} (hx : x ∈ Ico (0:ℝ) (1/9)) :
    q89 x ∈ Ico (0:ℝ) 1 := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hden : 0 < 1-3*x := by linarith
  refine ⟨?_, ?_⟩
  · unfold q89
    have h1 : 0 ≤ 1-x := by linarith
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) h1) (by positivity)
  · apply sub_pos.mp
    rw [q92 x hden.ne']
    exact div_pos (by linarith) (by positivity)

private theorem q94 :
    Tendsto (fun x : ℝ => q89 (x/9)) (𝓝[<] 1) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (show ContinuousAt (fun x : ℝ => q89 (x/9)) 1 by
        unfold q89
        fun_prop (disch := norm_num)).tendsto
    have heq : q89 (1/9) = 1 := by norm_num [q89]
    rw [heq] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    exact (q93 ⟨by positivity [hx.1], div_lt_div_of_pos_right hx.2 (by norm_num)⟩).2

theorem q95 :
    Tendsto (fun x : ℝ => q90 (x/9) / (-Real.log (1-x))) (𝓝[<] 1)
      (𝓝 (3*Real.sqrt 3/(4*Real.pi))) := by
  let a : ℝ → ℝ := fun x => 1/(1-3*(x/9))^3
  have ha : Tendsto a (𝓝[<] 1) (𝓝 (a 1)) :=
    (show ContinuousAt a 1 by unfold a; fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  have hv := q88 1 ha (by norm_num [a]) q94 (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [q92 _ (by have := mem_Iio.mp hx; linarith), pow_one, div_eq_mul_inv]
    dsimp [a]
    rw [show (1-9*(x/9)) = 1-x by ring]
    ring)
  have hw := (show ContinuousAt (fun x : ℝ => 1/(1-3*(x/9))) 1 by
    fun_prop (disch := norm_num)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
  convert hw.mul hv using 1
  · ext x
    rw [q90, mul_div_assoc]
  · norm_num
    ring

noncomputable def q96 (x : ℝ) : ℝ := Real.exp (q66*(1-x))
noncomputable def q97 (y : ℝ) : ℝ := y*(9-y)^2/(y+3)^3
noncomputable def q98 (x : ℝ) : ℝ :=
  ((4/3)*q96 x/(q96 x+3)) * q33 (q97 (q96 x))

theorem q99 : q96 1 = 1 := by simp [q96]

theorem q100 {x : ℝ} (hx : x < 1) : 1 < q96 x := by
  exact Real.one_lt_exp_iff.mpr (mul_pos q67 (sub_pos.mpr hx))

theorem q101 (y : ℝ) (hy : y+3 ≠ 0) :
    1 - q97 y = 27*(y-1)^2/(y+3)^3 := by
  unfold q97
  field_simp
  ring

theorem q102 {y : ℝ} (hy : 1 < y) :
    q97 y ∈ Ico (0:ℝ) 1 := by
  have hp : 0 < y := by linarith
  have hd : 0 < y+3 := by positivity
  refine ⟨?_, ?_⟩
  · unfold q97
    positivity
  · apply sub_pos.mp
    rw [q101 y hd.ne']
    exact div_pos (by have := sub_pos.mpr hy; positivity) (by positivity)

theorem q103 : HasDerivAt q96 (-q66) 1 := by
  unfold q96
  convert (((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (hasDerivAt_id (1:ℝ))).const_mul q66).exp using 1
  · funext x; rfl
  · change -q66 = Real.exp (q66*(1-1)) * (q66*(0-1))
    norm_num

theorem q104 :
    Tendsto (fun x : ℝ => q98 x / (-Real.log (1-x))) (𝓝[<] 1)
      (𝓝 (1/(Real.pi * Real.sqrt 3))) := by
  have hy : Tendsto q96 (𝓝[<] 1) (𝓝 1) := by
    simpa [q99] using q103.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
  have hv : Tendsto (fun x => q97 (q96 x)) (𝓝[<] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt q97 1 := by unfold q97; fun_prop (disch := norm_num)
      have hh := h.tendsto.comp hy
      rw [show q97 1 = 1 by norm_num [q97]] at hh
      exact hh
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (q102 (q100 (mem_Iio.mp hx))).2
  have hds : Tendsto (dslope q96 1) (𝓝[<] 1) (𝓝 (-q66)) := by
    have h := (continuousAt_dslope_same.mpr q103.differentiableAt).tendsto
    rw [dslope_same, q103.deriv] at h
    exact h.mono_left nhdsWithin_le_nhds
  let a : ℝ → ℝ := fun x => 27*(dslope q96 1 x)^2/(q96 x+3)^3
  have ha : Tendsto a (𝓝[<] 1) (𝓝 (27*(-q66)^2/((1:ℝ)+3)^3)) :=
    (tendsto_const_nhds.mul (hds.pow 2)).div ((hy.add_const 3).pow 3) (by norm_num)
  have heq : ∀ᶠ x : ℝ in 𝓝[<] 1, 1 - q97 (q96 x) = (1-x)^2*a x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hlt := mem_Iio.mp hx
    have hne := hlt.ne
    have hy0 := q100 hlt
    have hd : 0 < q96 x+3 := by linarith
    rw [q101 _ hd.ne']
    unfold a
    rw [dslope_of_ne _ hne, slope_def_field, q99]
    have hn : x-1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp
    ring
  have hpos := q67
  have hp : 0 < (27:ℝ)*(-q66)^2/((1:ℝ)+3)^3 :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (neg_ne_zero.mpr hpos.ne'))) (by norm_num)
  have hh := q88 2 ha hp hv heq
  have hw := ((tendsto_const_nhds (x := (4/3:ℝ))).mul hy).div (hy.add_const 3) (by norm_num)
  convert hw.mul hh using 1
  · ext x
    rw [q98, mul_div_assoc]
    rfl
  · have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    norm_num
    field_simp [Real.pi_ne_zero, show Real.sqrt 3 ≠ 0 by positivity]
    nlinarith only [h]

end A274600

end

-- Finite inverse-power expansions satisfy the recurrence to their asserted order.
section

open Filter Topology Asymptotics Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a274600

namespace A274600

noncomputable def q105 (n : ℕ) : ℝ := (n : ℝ)⁻¹

theorem q106 : Tendsto q105 atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

noncomputable def q107 : ℝ := 4 * Real.pi / (3 * Real.sqrt 3)

noncomputable def q108 (n : ℕ) : ℝ :=
  q107 * (A002893 n : ℝ) / 9^n

noncomputable def q109 (c : ℕ → ℝ) (k : ℕ) : ℝ := c k / 4^k

noncomputable def q110 (c : ℕ → ℝ) (q82 : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range q82, q109 c j * x^(j+1)

theorem q111 (c : ℕ → ℝ) (q82 : ℕ) (x : ℝ) :
    AnalyticAt ℝ (q110 c q82) x := by
  unfold q110
  fun_prop

theorem q112 (n : ℕ) :
    (A002893 n : ℝ) / ((3 : ℝ) ^ ((2 : ℝ) * n + 3 / 2) / (4 * Real.pi * n)) =
      (n : ℝ) * q108 n := by
  have hr : (3 : ℝ) ^ ((2 : ℝ) * n + 3/2) = (9 : ℝ)^n * (3 * Real.sqrt 3) := by
    rw [Real.rpow_add (by norm_num), show (2 : ℝ) * n = ((2*n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, show (3:ℝ)^2 = 9 by norm_num,
      show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hr]
  simp only [q108, q107, div_div_eq_mul_div]
  ring

theorem q113 {c : ℕ → ℝ} (hc : IsExpansion c) (q82 : ℕ) :
    (fun n : ℕ => q108 n - q110 c q82 (q105 n))
      =O[atTop] (fun n : ℕ => q105 n ^ (q82+1)) := by
  have hh := (isBigO_refl q105 atTop).mul (hc q82)
  refine hh.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [q112, mul_sub, show q105 n * ((n : ℝ) * q108 n) = q108 n by
      simp [q105, hn']]
    rw [mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [q105, q109, pow_succ, mul_pow, inv_pow]
    ring
  · exact Eventually.of_forall fun n => by simp [q105, pow_succ, inv_pow, mul_comm, one_div]

theorem q114 (n : ℕ) :
    9 * ((n : ℝ)+2)^2 * q108 (n+2) -
        (10*(n:ℝ)^2+30*n+23) * q108 (n+1) +
        ((n:ℝ)+1)^2 * q108 n = 0 := by
  have hrec : ((n : ℝ) + 2)^2 * (A002893 (n+2) : ℝ) =
      (10 * (n : ℝ)^2 + 30*n + 23) * A002893 (n+1) -
        9 * ((n : ℝ)+1)^2 * A002893 n := by exact_mod_cast q11 n
  simp only [q108, pow_succ (9 : ℝ) n, pow_succ (9 : ℝ) (n+1)]
  field_simp
  linear_combination q107 * hrec

noncomputable def q115 (j : ℝ) (x : ℝ) := x / (1 + j*x)

theorem q116 (j : ℝ) : AnalyticAt ℝ (q115 j) 0 := by
  unfold q115
  fun_prop (disch := norm_num)

theorem q117 (j n : ℕ) (hn : 0 < n) :
    q115 j (q105 n) = q105 (n+j) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [q115, q105, Nat.cast_add]
  field_simp

theorem q118 {c : ℕ → ℝ} (hc : IsExpansion c) (q82 j : ℕ) :
    (fun n : ℕ => q108 (n+j) - q110 c q82 (q115 j (q105 n)))
      =O[atTop] (fun n : ℕ => q105 n ^ (q82+1)) := by
  have hh := (q113 hc q82).comp_tendsto (tendsto_add_atTop_nat j)
  have hpow : (fun n : ℕ => q105 (n+j) ^ (q82+1))
      =O[atTop] (fun n : ℕ => q105 n ^ (q82+1)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [one_mul, q105, norm_pow, Nat.cast_add, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ)+(j:ℝ))⁻¹),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg j)
  refine (hh.trans hpow).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [q117 j n hn]

noncomputable def q119 (c : ℕ → ℝ) (q82 : ℕ) (x : ℝ) : ℝ :=
    9*(1+2*x)^2 * q110 c q82 (q115 2 x) -
      (10+30*x+23*x^2) * q110 c q82 (q115 1 x) +
      (1+x)^2 * q110 c q82 x

theorem q120 (c : ℕ → ℝ) (q82 : ℕ) :
    AnalyticAt ℝ (q119 c q82) 0 := by
  unfold q119
  have h1 := (q111 c q82 (q115 1 0)).comp (q116 1)
  have h2 := (q111 c q82 (q115 2 0)).comp (q116 2)
  change AnalyticAt ℝ (fun x => 9*(1+2*x)^2 * (q110 c q82 ∘ q115 2) x -
    (10+30*x+23*x^2) * (q110 c q82 ∘ q115 1) x + (1+x)^2 * q110 c q82 x) 0
  have h0 := q111 c q82 0
  fun_prop

theorem q121 {c : ℕ → ℝ} (hc : IsExpansion c) (q82 : ℕ) :
    (fun n : ℕ => q119 c q82 (q105 n))
      =O[atTop] (fun n : ℕ => q105 n^(q82+1)) := by
  have hm (p : ℝ → ℝ) (hp : ContinuousAt p 0)
      {f : ℕ → ℝ} (hf : f =O[atTop] fun n => q105 n ^ (q82+1)) :
      (fun n : ℕ => p (q105 n) * f n) =O[atTop] fun n => q105 n^(q82+1) := by
    have h := isBigO_const_of_tendsto (hp.tendsto.comp q106) (one_ne_zero : (1:ℝ) ≠ 0)
    simpa [Function.comp_def] using h.mul hf
  have h2 := hm (fun x => 9*(1+2*x)^2) (by fun_prop) (q118 hc q82 2)
  have h1 := hm (fun x => 10+30*x+23*x^2) (by fun_prop) (q118 hc q82 1)
  have h0 := hm (fun x => (1+x)^2) (by fun_prop) (q113 hc q82)
  refine ((h2.sub h1).add h0).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hh := q114 n
  dsimp [q119, q105]
  push_cast
  field_simp
  linear_combination -hh

theorem q122 {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {q82 : ℕ}
    (hsmall : (fun n => f (q105 n)) =O[atTop] fun n => q105 n ^ q82)
    (k : ℕ) (hk : k < q82) : PowerSeries.coeff k (q15 f) = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let a := fun j => PowerSeries.coeff j (q15 f)
    have h0 (x : ℝ) : (ofScalars ℝ a).partialSum (k+1) x = a k * x^k := by
      rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
      simp only [ofScalars_apply_eq, smul_eq_mul, a]
      rw [Finset.sum_eq_zero, zero_add]
      intro i hi
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).trans hk), zero_mul]
    have ht : (fun n : ℕ => f (q105 n) - a k * q105 n ^ k)
        =O[atTop] (fun n : ℕ => q105 n ^ (k+1)) := by
      have hh := ((q24 hf).isBigO_sub_partialSum_pow (k+1)).comp_tendsto q106
      change (fun n => f (0 + q105 n) - (ofScalars ℝ a).partialSum (k+1) (q105 n)) =O[atTop] (fun n => ‖q105 n‖^(k+1)) at hh
      simpa only [zero_add, h0, Real.norm_of_nonneg
        ((show ∀ n, 0 ≤ q105 n from fun n => by unfold q105; positivity) _)] using hh
    have hp : (fun n : ℕ => q105 n ^ q82) =O[atTop] (fun n : ℕ => q105 n^(k+1)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hinv : 0 ≤ q105 n := by unfold q105; positivity
      have hinv1 : q105 n ≤ 1 := inv_le_one_of_one_le₀ hn'
      simp only [one_mul, Real.norm_of_nonneg (pow_nonneg hinv _)]
      exact pow_le_pow_of_le_one hinv hinv1 (by omega)
    have hs := ((hsmall.trans hp).sub ht).congr_left
      (fun n => by ring : ∀ n : ℕ, f (q105 n) - (f (q105 n) - a k * q105 n^k) =
        a k * q105 n^k)
    have hsc := hs.mul (isBigO_refl (fun n : ℕ => (n:ℝ)^k) atTop)
    have hcst : (fun _ : ℕ => a k) =O[atTop] q105 := by
      refine hsc.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp [q105, inv_pow, hn']
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        simp [q105, inv_pow, pow_succ', hn']
    exact tendsto_nhds_unique tendsto_const_nhds (hcst.trans_tendsto q106)

end A274600

end

-- The formal Laplace transform turns shifts into exponential factors.
section

open Filter Topology Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a274600

namespace A274600

noncomputable def q123 : ℝ⟦X⟧ →ₗ[ℝ] ℝ⟦X⟧ where
  toFun p := X * PowerSeries.mk fun n => (n.factorial : ℝ) * PowerSeries.coeff n p
  map_add' p q := by
    ext n
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, map_add, mul_add]
  map_smul' r p := by
    ext n
    cases n <;> simp [PowerSeries.coeff_succ_X_mul, mul_left_comm]

@[simp] theorem lap_coeff_zero (p : ℝ⟦X⟧) : PowerSeries.coeff 0 (q123 p) = 0 := by
  change PowerSeries.coeff 0 ((X : ℝ⟦X⟧) * _) = 0
  exact PowerSeries.coeff_zero_X_mul _

theorem q124 (p : ℝ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n+1) (q123 p) = (n.factorial : ℝ) * PowerSeries.coeff n p := by
  change PowerSeries.coeff (n+1) ((X : ℝ⟦X⟧) * _) = _
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

noncomputable def q125 (j : ℝ) : ℝ⟦X⟧ := (PowerSeries.exp ℝ).rescale (-j)

theorem q126 (j : ℝ) (n : ℕ) :
    PowerSeries.coeff n (q125 j) = (-j)^n / (n.factorial : ℝ) := by
  simp [q125, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem q127 (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    q15 (fun x => f x ^ k) = (q15 f)^k := by
  induction k with
  | zero => simp [q20]
  | succ k ih =>
    simp_rw [pow_succ]
    erw [q17 (hf.pow k) hf, ih]

theorem q128 (j : ℝ) (hj : j ≠ 0) (k n : ℕ) :
    PowerSeries.coeff n (q15 (fun x => 1 / (1+j*x)^(k+1))) =
      (-j)^n * (Nat.choose (k+n) k : ℝ) := by
  let r := (-j)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hj)
  have hx (x : ℝ) : 1+j*x = (r-x) * (-j) := by
    dsimp [r]
    calc
      _ = (-j)⁻¹*(-j) - x*(-j) := by rw [inv_mul_cancel₀ (neg_ne_zero.mpr hj)]; ring
      _ = _ := by ring
  have hfun : (fun x => 1 / (1+j*x)^(k+1)) =
      (fun x => r^(k+1) * (1 / (r-x)^(k+1))) := by
    funext x
    rw [hx, mul_pow, one_div, mul_inv_rev, ← inv_pow]
    simp only [one_div, r]
  have q4 := (Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero k hr).hasFPowerSeriesAt.const_smul
    (c := r^(k+1))
  rw [← ofScalars_smul] at q4
  rw [hfun]
  erw [q23 q4, PowerSeries.coeff_mk]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show n+k+1 = (k+1)+n by omega]
  have hpow : r^(k+1) * (r^((k+1)+n))⁻¹ = (-j)^n := by
    rw [pow_add r (k+1) n, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hr), mul_one, ← inv_pow, show r⁻¹ = -j by simp [r]]
  rw [← mul_assoc, hpow]

theorem q129 (j : ℝ) (k : ℕ) :
    q15 (fun x : ℝ => q115 j x ^ (k+1)) =
      q123 (q125 j * (C (1 / ((k.factorial : ℕ) : ℝ)) * X^k)) := by
  have h1 : AnalyticAt ℝ (fun x : ℝ => x^(k+1)) 0 := by fun_prop
  have h2 : AnalyticAt ℝ (fun x : ℝ => 1/(1+j*x)^(k+1)) 0 := by fun_prop (disch := norm_num)
  have hf : (fun x : ℝ => q115 j x ^ (k+1)) =
      (fun x => x^(k+1) * (1/(1+j*x)^(k+1))) := by funext x; simp [q115, div_eq_mul_inv, mul_pow, inv_pow]
  rw [hf, q17 h1 h2, q127 _ (by fun_prop), q21]
  ext n
  cases n with
  | zero => simp [pow_succ, ← mul_assoc, ← mul_rotate]
  | succ n =>
    rw [q124, show (X : ℝ⟦X⟧)^(k+1) * q15 (fun x => 1/(1+j*x)^(k+1)) =
      X * (q15 (fun x => 1/(1+j*x)^(k+1)) * X^k) by ring,
      PowerSeries.coeff_succ_X_mul, show q125 j * (C (1 / ((k.factorial : ℕ) : ℝ)) * X^k) =
        ((q125 j) * C (1 / ((k.factorial : ℕ) : ℝ))) * X^k by ring]
    rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
    by_cases hn : k ≤ n
    · rw [if_pos hn, if_pos hn, PowerSeries.coeff_mul_C, q126]
      by_cases hj : j = 0
      · subst j
        simp only [zero_mul, add_zero, one_pow, div_one, q15, PowerSeries.coeff_mk, neg_zero]
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
        cases n' with
        | zero => simp [Nat.factorial_ne_zero]
        | succ n' =>
          rw [Nat.add_sub_cancel_left, iteratedDeriv_succ']
          simp
      · rw [q128 j hj]
        have hchoose : (Nat.choose (k+(n-k)) k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
            (n.factorial : ℝ) := by
          rw [Nat.add_sub_of_le hn]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
        field_simp
        linear_combination (-j)^(n-k) * hchoose
    · simp [hn]

theorem q130 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) 0) :
    q15 (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, q15 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q20]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi := hf i (mem_insert_self ..)
    have hfs : ∀ j ∈ s, AnalyticAt ℝ (f j) 0 := fun j hj => hf j (mem_insert_of_mem hj)
    have hsum : AnalyticAt ℝ (fun x => ∑ j ∈ s, f j x) 0 := by fun_prop
    rw [q18 hfi hsum, ih hfs]

noncomputable def q131 (c : ℕ → ℝ) (q82 : ℕ) : ℝ⟦X⟧ :=
  ∑ j ∈ range q82, C (q109 c j / (j.factorial : ℝ)) * X^j

theorem q132 (c : ℕ → ℝ) (q82 n : ℕ) :
    PowerSeries.coeff n (q131 c q82) = if n < q82 then q109 c n / (n.factorial : ℝ) else 0 := by
  simp [q131, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    mul_ite, Finset.mem_range]

theorem q133 (c : ℕ → ℝ) (q82 : ℕ) (j : ℝ) :
    q15 (fun x => q110 c q82 (q115 j x)) = q123 (q125 j * q131 c q82) := by
  unfold q110
  have h (k : ℕ) : AnalyticAt ℝ (fun x => q109 c k * q115 j x ^ (k+1)) 0 := by
    have hS := q116 j
    fun_prop
  rw [q130 _ _ (fun k _ => h k), q131, mul_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have hp : AnalyticAt ℝ (fun x => q115 j x ^ (k+1)) 0 := (q116 j).pow _
  rw [q17 (by fun_prop : AnalyticAt ℝ (fun _ : ℝ => q109 c k) 0) hp,
    q20, q129]
  have hmul (r : ℝ) (p : ℝ⟦X⟧) : C r * p = r • p := by
    ext n
    simp [PowerSeries.coeff_C_mul]
  rw [hmul, ← map_smul, ← hmul]
  rw [show q109 c k / (k.factorial : ℝ) = q109 c k * (1 / (k.factorial : ℝ)) by ring,
    show C (q109 c k * (1 / (k.factorial : ℝ))) =
      C (q109 c k) * C (1 / (k.factorial : ℝ)) from map_mul _ _ _]
  congr 1
  ring

end A274600

end

-- Taking q15 coefficients of the residual gives the formal Borel equation.
section

open Filter Topology Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries
open OMA.S_oeis_a274600

namespace A274600

private theorem q134 (a : ℝ) (p : ℝ⟦X⟧) : q123 (C a * p) = C a * q123 p := by
  ext n
  cases n <;> simp [PowerSeries.coeff_C_mul, q124, mul_left_comm]

private theorem q135 (p : ℝ⟦X⟧) :
    X^2 * q123 (PowerSeries.derivative ℝ p) =
      X * q123 p - X^2 * C (PowerSeries.coeff 0 p) := by
  ext n
  cases n with
  | zero => simp [pow_two, mul_assoc]
  | succ n =>
    cases n with
    | zero => simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ n =>
      cases n <;> simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, q124,
        PowerSeries.coeff_X, PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
        mul_comm]

private theorem q135₂ (p : ℝ⟦X⟧) :
    X^2 * q123 (PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p)) =
      q123 p - X * C (PowerSeries.coeff 0 p) - X^2 * C (PowerSeries.coeff 1 p) := by
  ext n
  cases n with
  | zero =>
    simp [pow_two, mul_assoc, show constantCoeff (q123 p) = 0 by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lap_coeff_zero]]
  | succ n =>
    cases n with
    | zero => simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, q124]
    | succ n =>
      cases n <;> simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, q124,
        PowerSeries.coeff_X, PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul,
        mul_comm, mul_left_comm]

private theorem q136 (j : ℝ) :
    PowerSeries.derivative ℝ (q125 j) = C (-j) * q125 j := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, q126, q126]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp [Nat.factorial_ne_zero, Nat.cast_add_one_ne_zero]

private theorem q137 (j : ℝ) : PowerSeries.coeff 0 (q125 j) = 1 := by
  simp [q126]

private theorem q138 (j : ℝ) : PowerSeries.coeff 1 (q125 j) = -j := by
  simp [q126]

private theorem q139 (a b c j : ℝ) (p : ℝ⟦X⟧) :
    let D := PowerSeries.derivative ℝ
    (C a + C b * X + C c * X^2) * q123 (q125 j * p) =
      X^2 * q123 (q125 j * (C a * D (D p) + C (b-2*a*j) * D p +
          C (c - b*j + a*j^2) * p)) +
        X * C (a * PowerSeries.coeff 0 p) +
        X^2 * C (a * PowerSeries.coeff 1 p + (b-a*j) * PowerSeries.coeff 0 p) := by
  dsimp
  let D := PowerSeries.derivative ℝ
  let e := q125 j
  have he0 : constantCoeff e = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact q137 j
  have h0 : PowerSeries.coeff 0 (e*p) = PowerSeries.coeff 0 p := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, he0, one_mul]
  have h1 : PowerSeries.coeff 1 (e*p) = PowerSeries.coeff 1 p - j * PowerSeries.coeff 0 p := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, he0, show PowerSeries.coeff 1 e = -j from q138 j,
      sub_eq_add_neg]
  have hD : D (e*p) = e*(D p-C j*p) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, q136, map_neg]
    ring
  have hD₂ : D (D (e*p)) = e*(D (D p) - C (2*j)*D p + C (j^2)*p) := by
    rw [hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul, q136, map_sub,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
      map_neg, map_mul, map_pow, map_ofNat]
    ring
  have hPoly : C a * D (D (e*p)) + C b * D (e*p) + C c * (e*p) =
      e*(C a * D (D p) + C (b-2*a*j) * D p + C (c-b*j+a*j^2)*p) := by
    rw [hD₂, hD]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat]
    ring
  rw [← hPoly, map_add, map_add, q134, q134, q134]
  rw [show X^2 * (C a * q123 (D (D (e*p))) + C b * q123 (D (e*p)) + C c * q123 (e*p)) =
    C a * (X^2 * q123 (D (D (e*p)))) + C b * (X^2 * q123 (D (e*p))) + C c * X^2 * q123 (e*p) by ring]
  rw [q135₂, q135, h0, h1]
  simp only [map_mul, map_add, map_sub]
  ring

noncomputable def q140 (c : ℕ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => q109 c n / (n.factorial : ℝ)

noncomputable def q141 : ℝ⟦X⟧ := 9 * q125 2 - 10 * q125 1 + 1
noncomputable def q142 : ℝ⟦X⟧ := 2 - 10 * q125 1
noncomputable def q143 : ℝ⟦X⟧ := 1 - 3 * q125 1

private theorem q144 (p : ℝ⟦X⟧) :
    let D := PowerSeries.derivative ℝ
    9*(1+2*X)^2*q123 (q125 2*p) -
      (10+30*X+23*X^2)*q123 (q125 1*p) +
      (1+X)^2*q123 (q125 0*p) =
      X^2 * q123 (q141*D (D p) + q142*D p + q143*p) := by
  dsimp
  have h₁ := q139 9 36 36 2 p
  have h₂ := q139 10 30 23 1 p
  have h₃ := q139 1 2 1 0 p
  norm_num at h₁ h₂ h₃
  simp only [map_ofNat] at h₁ h₂ h₃
  rw [show (9*(1+2*X)^2 : ℝ⟦X⟧) = 9+36*X+36*X^2 by ring,
    show ((1+X)^2 : ℝ⟦X⟧) = 1+2*X+X^2 by ring, h₁, h₂, h₃]
  have h0 : q125 0 = 1 := by
    ext n
    cases n <;> simp [q126, PowerSeries.coeff_one]
  simp only [h0, one_mul, q141, q142, q143]
  rw [show (9*q125 2 - 10*q125 1 + 1) *
      PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p) +
      (2 - 10 * q125 1) * PowerSeries.derivative ℝ p +
      (1 - 3 * q125 1) * p =
      q125 2 * (9 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p)) -
      q125 1 * (10 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p) +
        10 * PowerSeries.derivative ℝ p + 3*p) +
        (PowerSeries.derivative ℝ (PowerSeries.derivative ℝ p) +
          2*PowerSeries.derivative ℝ p + p) by ring]
  simp only [map_add, map_sub]
  ring

private theorem q145 (c : ℕ → ℝ) (q82 : ℕ) :
    q15 (q119 c q82) =
      X^2 * q123 (q141 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ (q131 c q82)) +
        q142 * PowerSeries.derivative ℝ (q131 c q82) + q143 * q131 c q82) := by
  let p2 : ℝ → ℝ := fun x => 9*(1+2*x)^2
  let p1 : ℝ → ℝ := fun x => 10+30*x+23*x^2
  let p0 : ℝ → ℝ := fun x => (1+x)^2
  let q2 : ℝ → ℝ := fun x => q110 c q82 (q115 2 x)
  let q1 : ℝ → ℝ := fun x => q110 c q82 (q115 1 x)
  let q0 : ℝ → ℝ := fun x => q110 c q82 (q115 0 x)
  have hp2 : AnalyticAt ℝ p2 0 := by dsimp [p2]; fun_prop
  have hp1 : AnalyticAt ℝ p1 0 := by dsimp [p1]; fun_prop
  have hp0 : AnalyticAt ℝ p0 0 := by dsimp [p0]; fun_prop
  have hq (j : ℝ) : AnalyticAt ℝ (fun x => q110 c q82 (q115 j x)) 0 :=
    (q111 c q82 (q115 j 0)).comp (q116 j)
  have hx : AnalyticAt ℝ (fun x : ℝ => x) 0 := by fun_prop
  have hlin (a b : ℝ) : q15 (fun x : ℝ => a+b*x) = C a+C b*X := by
    have hb : AnalyticAt ℝ (fun x : ℝ => b*x) 0 := by fun_prop
    rw [q18 analyticAt_const hb, q17 analyticAt_const hx, q20, q20, q21]
  have ht2 : q15 p2 = 9*(1+2*X)^2 := by
    unfold p2
    have hp : AnalyticAt ℝ (fun x : ℝ => 1+2*x) 0 := by fun_prop
    erw [q17 analyticAt_const (hp.pow 2), q20, q127 _ hp, hlin]
    simp only [map_one, map_ofNat]
  have ht1 : q15 p1 = 10+30*X+23*X^2 := by
    unfold p1
    have hlin' : AnalyticAt ℝ (fun x : ℝ => 10+30*x) 0 := by fun_prop
    have hquad : AnalyticAt ℝ (fun x : ℝ => 23*x^2) 0 := by fun_prop
    erw [q18 hlin' hquad, hlin, q17 analyticAt_const (hx.pow 2), q20,
      q127 _ hx, q21]
    simp only [map_ofNat]
  have ht0 : q15 p0 = (1+X)^2 := by
    unfold p0
    have hp : AnalyticAt ℝ (fun x : ℝ => 1+x) 0 := by fun_prop
    rw [q127 _ hp, show (fun x : ℝ => 1+x) = (fun x : ℝ => 1+1*x) by simp, hlin]
    simp
  have htq2 : q15 q2 = q123 (q125 2*q131 c q82) := q133 c q82 2
  have htq1 : q15 q1 = q123 (q125 1*q131 c q82) := q133 c q82 1
  have htq0 : q15 q0 = q123 (q125 0*q131 c q82) := q133 c q82 0
  have heq : q119 c q82 = fun x => p2 x*q2 x-p1 x*q1 x+p0 x*q0 x := by
    funext x
    simp [q119, p2,p1,p0,q2,q1,q0,q115]
  erw [heq, q18 ((hp2.mul (hq 2)).sub (hp1.mul (hq 1))) (hp0.mul (hq 0)),
    q19 (hp2.mul (hq 2)) (hp1.mul (hq 1)), q17 hp2 (hq 2),
    q17 hp1 (hq 1), q17 hp0 (hq 0), ht2, ht1, ht0, htq2, htq1, htq0]
  exact q144 _

theorem q146 {c : ℕ → ℝ} (hc : IsExpansion c) :
    let p := q140 c
    let D := PowerSeries.derivative ℝ
    q141 * D (D p) + q142 * D p + q143 * p = 0 := by
  dsimp
  ext n
  rw [map_zero]
  let q82 := n+3
  have hzero := q122 (q120 c q82) (q121 hc q82) (n+3)
    (by omega : n+3 < q82+1)
  rw [q145, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, q124] at hzero
  have hf0 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hcoef := (mul_eq_zero.mp hzero).resolve_left hf0
  simp only [map_add, PowerSeries.coeff_mul, ← sum_add_distrib] at hcoef ⊢
  convert hcoef using 1
  apply sum_congr rfl
  intro p hp
  have hpp := mem_antidiagonal.mp hp
  have h0 : p.2 < q82 := by dsimp [q82]; omega
  have h1 : p.2+1 < q82 := by dsimp [q82]; omega
  have h2 : p.2+1+1 < q82 := by dsimp [q82]; omega
  simp [PowerSeries.coeff_derivative, q140, q132, h0, h1, h2]

end A274600

end

-- The ordinary q46 function fixes the constant coefficient of the expansion.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries
open scoped PowerSeries

namespace A274600

open OMA.S_oeis_a274600

theorem q147 (n : ℕ) : A002893 n ≤ 9^n := by
  let b : ℕ → ℕ := fun k => n.choose k * 2^k
  have hsum : ∑ k ∈ range (n+1), b k = 3^n := by
    simpa [b, mul_comm] using (add_pow (2:ℕ) 1 n).symm
  unfold A002893
  calc
    _ ≤ ∑ k ∈ range (n+1), (b k)^2 := by
      apply sum_le_sum
      intro k _
      have h := Nat.choose_le_two_pow (2*k) k
      rw [pow_mul] at h
      have h' := Nat.mul_le_mul_left (n.choose k ^ 2) h
      have h2 : ((2:ℕ)^k)^2 = (4:ℕ)^k := by
        rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
        rfl
      simpa [b, mul_pow, Nat.mul_comm, h2] using h'
    _ ≤ (∑ k ∈ range (n+1), b k)^2 := by
      rw [pow_two, sum_mul]
      apply sum_le_sum
      intro k hk
      rw [pow_two]
      apply Nat.mul_le_mul_left
      exact single_le_sum (fun _ _ => Nat.zero_le _) hk
    _ = 9^n := by rw [hsum, ← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num

noncomputable def q148 (n : ℕ) : ℝ := (A002893 n : ℝ)/9^n

noncomputable def q149 : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun n => (A002893 n : ℂ))

private theorem q150 : (↑((1 : NNReal)/9) : ENNReal) ≤ q149.radius := by
  have h := q149.le_radius_of_bound 1 (r := (1:NNReal)/9) (by
    intro n
    have hn : (A002893 n : ℝ) ≤ (9:ℝ)^n := by exact_mod_cast q147 n
    rw [show ‖q149 n‖ = (A002893 n : ℝ) by
      simp [q149], NNReal.coe_div]
    push_cast
    rw [div_pow, one_pow]
    simpa [div_eq_mul_inv] using (div_le_one (by positivity : 0 < (9:ℝ)^n)).mpr hn)
  exact h

private theorem q151 : HasFPowerSeriesAt q149.sum q149 0 :=
  (q149.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) q150)).hasFPowerSeriesAt

private theorem q152 : AnalyticAt ℂ q46 0 :=
  q53 (by norm_num) (by rw [q51]; exact Metric.mem_ball_self zero_lt_one)

private theorem q153 : q46 0 = 1 := by
  simp [q46, q45, q51, q40]

private theorem q154 :
    let P : ℂ⟦X⟧ := X - 10*X^2 + 9*X^3
    let D := PowerSeries.derivative ℂ
    let g := q15 q46
    D (P * D g) + (9*X-3)*g = 0 := by
  dsimp
  let p : ℂ → ℂ := fun z => z*(1-z)*(1-9*z)
  let q : ℂ → ℂ := fun z => 9*z-3
  have ha := q152
  have hP (z : ℂ) : AnalyticAt ℂ p z := by unfold p; fun_prop
  have hQ (z : ℂ) : AnalyticAt ℂ q z := by unfold q; fun_prop
  have hm : AnalyticAt ℂ (fun z => p z * deriv q46 z) 0 := (hP 0).mul ha.deriv
  have hn : AnalyticAt ℂ (fun z => q z * q46 z) 0 := (hQ 0).mul ha
  have heq : (fun z : ℂ => deriv (fun w => p w * deriv q46 w) z + q z * q46 z) =ᶠ[𝓝 0]
      (fun _ => 0) := by
    filter_upwards [q54, ha.eventually_analyticAt] with z hz hz'
    have hdp : deriv p z = 1-20*z+27*z^2 := by
      unfold p
      rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_fun_mul (by fun_prop) (by fun_prop),
        deriv_fun_sub (by fun_prop) (by fun_prop), deriv_fun_sub (by fun_prop) (by fun_prop)]
      simp
      ring
    rw [deriv_fun_mul (hP z).differentiableAt hz'.deriv.differentiableAt, hdp]
    dsimp [p,q]
    linear_combination hz
  have hs := q16 heq
  have hId : AnalyticAt ℂ (fun z : ℂ => z) 0 := by fun_prop
  have h9 : AnalyticAt ℂ (fun z : ℂ => 9*z) 0 := by fun_prop
  have hL (a : ℂ) : q15 (fun z : ℂ => 1 - a*z) = 1 - C a*X := by
    have h : AnalyticAt ℂ (fun z : ℂ => a*z) 0 := by fun_prop
    erw [q19 (analyticAt_const (v := (1:ℂ))) h, q17 analyticAt_const hId, q21,
      q20, q20, map_one]
  have hp : q15 p = X - 10*X^2 + 9*X^3 := by
    unfold p
    have hp1 : AnalyticAt ℂ (fun z : ℂ => 1-z) 0 := by fun_prop
    have hp9 : AnalyticAt ℂ (fun z : ℂ => 1-9*z) 0 := by fun_prop
    erw [q17 (hId.mul hp1) hp9, q17 hId hp1, q21,
      show (fun z : ℂ => 1-z) = (fun z : ℂ => 1-1*z) by simp, hL, hL]
    simp only [map_one, map_ofNat]
    ring
  have hq : q15 q = 9*X-3 := by
    unfold q
    erw [q19 h9 (analyticAt_const (v := (3:ℂ))), q17 analyticAt_const hId,
      q21, q20, q20]
    simp only [map_ofNat]
  erw [q18 hm.deriv hn, q22, q17 (hP 0) ha.deriv, q22,
    q17 (hQ 0) ha, hp, hq, q20, map_zero] at hs
  exact hs

private theorem q155 (n : ℕ) : PowerSeries.coeff n (q15 q46) = (A002893 n : ℂ) := by
  let g := q15 q46
  let D := PowerSeries.derivative ℂ
  have h := q154
  dsimp at h
  change D ((X - 10*X^2 + 9*X^3) * D g) + (9*X-3)*g = 0 at h
  have hmul (n : ℕ) : PowerSeries.coeff (n+2) (X^3*D g) = (n : ℂ) * PowerSeries.coeff n g := by
    cases n with
    | zero => simp [pow_succ, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ n => simp [pow_succ, mul_assoc, PowerSeries.coeff_succ_X_mul,
        D, PowerSeries.coeff_derivative, Nat.cast_add_one, mul_comm]
  have hrec (m : ℕ) :
      ((m:ℂ)+2)^2 * PowerSeries.coeff (m+2) g =
        (10*(m:ℂ)^2+30*m+23)*PowerSeries.coeff (m+1) g -
          9*((m:ℂ)+1)^2*PowerSeries.coeff m g := by
    have hh := congrArg (PowerSeries.coeff (R := ℂ) (m+1)) h
    rw [map_add, map_zero, PowerSeries.coeff_derivative] at hh
    rw [add_mul, sub_mul, map_add, map_sub, mul_assoc 10, mul_assoc 9,
      show (10:ℂ⟦X⟧) = C 10 by simp only [map_ofNat], show (9:ℂ⟦X⟧) = C 9 by simp only [map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hmul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      show (X:ℂ⟦X⟧)^2*D g = X*(X*D g) by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hh
    rw [sub_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      show (3:ℂ⟦X⟧) = C 3 by simp only [map_ofNat], PowerSeries.coeff_C_mul] at hh
    push_cast at hh
    linear_combination hh
  have h0 : PowerSeries.coeff 0 g = 1 := by simp [g, q153]
  have h1 : PowerSeries.coeff 1 g = 3 := by
    have hh := q54.self_of_nhds
    have hz := q153
    simp only [zero_mul, zero_pow (by decide : (2:ℕ)≠0), mul_zero, sub_zero, add_zero, one_mul,
      zero_sub, hz, mul_one, zero_add] at hh
    have h1' : deriv q46 0 = 3 := by linear_combination hh
    simpa [g, iteratedDeriv_succ'] using h1'
  induction n using Nat.twoStepInduction with
  | zero => simpa only [show A002893 0 = 1 by rfl, Nat.cast_one] using h0
  | one => simpa only [show A002893 1 = 3 by rfl, Nat.cast_ofNat] using h1
  | more n ih0 ih1 =>
    have hh := hrec n
    change PowerSeries.coeff n g = _ at ih0
    change PowerSeries.coeff (n+1) g = _ at ih1
    rw [ih0, ih1] at hh
    have hr : ((n:ℂ)+2)^2 * (A002893 (n+2) : ℂ) =
      (10*(n:ℂ)^2+30*n+23)*(A002893 (n+1) : ℂ) -
        9*((n:ℂ)+1)^2*(A002893 n : ℂ) := by
      simpa using congrArg (algebraMap ℚ ℂ) (q11 n)
    change PowerSeries.coeff (n+2) g = _
    have hn : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    exact hh.trans hr.symm

private theorem q156 (x : ℝ) (hx : x ∈ Ico (0:ℝ) (1/9)) :
    q46 (x:ℂ) = q149.sum (x:ℂ) := by
  have hpoly : q15 q46 = q15 q149.sum := by
    rw [q23 (q151 : HasFPowerSeriesAt q149.sum
      (ofScalars ℂ (fun n => (A002893 n : ℂ))) 0)]
    ext n
    simpa only [PowerSeries.coeff_mk] using q155 n
  have hh : q46 =ᶠ[𝓝 (0:ℂ)] q149.sum := by
    have h1 := hasFPowerSeriesAt_iff.mp (q24 q152)
    have h2 := hasFPowerSeriesAt_iff.mp (q24 q151.analyticAt)
    rw [hpoly] at h1
    filter_upwards [h1,h2] with z hz hw
    simpa using hz.unique hw
  let S := Complex.ofReal '' Ico (0:ℝ) (1/9)
  have hS : IsPreconnected S := (convex_Ico (0:ℝ) (1/9)).isPreconnected.image _
    Complex.continuous_ofReal.continuousOn
  have h0 : (0:ℂ) ∈ S := ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
  have ha : AnalyticOnNhd ℂ q46 S := by
    rintro z ⟨x,hx,rfl⟩
    have hp : 0 < 1-3*x := by linarith [hx.2]
    have hv := q93 hx
    apply q53
    · exact_mod_cast hp.ne'
    · rw [Metric.mem_ball, dist_zero_right, show q44 (x:ℂ) = (q89 x:ℂ) by
        simp [q44, q89], Complex.norm_real, Real.norm_of_nonneg hv.1]
      exact hv.2
  have hb : AnalyticOnNhd ℂ q149.sum S := by
    rintro z ⟨x,hx,rfl⟩
    apply FormalMultilinearSeries.analyticOnNhd
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hx.1]
    apply lt_of_lt_of_le _ q150
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1]
    simpa [NNReal.coe_div] using hx.2
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb hS h0 hh ⟨x,hx,rfl⟩

theorem q157 {c : ℕ → ℝ} (hc : IsExpansion c) : c 0 = 1 := by
  have hscale : 0 < q107 := by unfold q107; positivity
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)*q108 n) atTop (𝓝 (c 0)) := by
    simpa [q112] using q12 hc 0
  have h : Tendsto (fun n : ℕ => (n:ℝ)*q148 n) atTop (𝓝 (c 0 / q107)) := by
    apply (h0.div_const q107).congr'
    filter_upwards with n
    dsimp [q108, q148]
    field_simp
  have hab := q14 (by simpa [Function.comp_def] using h.comp (tendsto_add_atTop_nat 1))
  have hg := q95
  have heq : (fun x => ∑' n : ℕ, q148 n * x^n) =ᶠ[𝓝[<] (1:ℝ)]
      (fun x => q90 (x/9)) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    have hx' : x/9 ∈ Ico (0:ℝ) (1/9) :=
       ⟨by have := hx.1; positivity, div_lt_div_of_pos_right hx.2 (by norm_num)⟩
    apply Complex.ofReal_injective
    rw [← q91, q156 _ hx', q149, ← ofScalarsSum, ofScalars_sum_eq,
      Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp [q148, smul_eq_mul, div_pow]
    ring
  rw [tendsto_congr' (heq.fun_div EventuallyEq.rfl)] at hab
  have hh := tendsto_nhds_unique hab hg
  unfold q107 at hh
  field_simp [Real.pi_ne_zero, show Real.sqrt 3 ≠ 0 by positivity] at hh
  linarith

end A274600

end

-- The Borel equation determines the remaining coefficients from the constant q9.
section

open Filter Topology Set Finset FormalMultilinearSeries PowerSeries Asymptotics
open scoped PowerSeries

namespace A274600

open OMA.S_oeis_a274600

noncomputable def q158 (z : ℂ) : ℂ := 9 * q69 z
noncomputable def q159 (z : ℂ) : ℂ := (4/3)*q158 z*q57 (q158 z)

theorem q160 : q158 0 = 9 := by simp [q158, q71]
theorem q161 (z : ℂ) : AnalyticAt ℂ q158 z := analyticAt_const.mul (q70 z)

theorem q162 (z : ℂ) : HasDerivAt q158 (-(q66:ℂ)*q158 z) z := by
  have h := (q73 z).const_mul (9:ℂ)
  apply h.congr_deriv
  unfold q158
  ring

theorem q163 (x : ℝ) : q158 x = (q96 x : ℂ) := by
  have h : (9:ℂ)=Complex.exp (q66:ℂ) := by
    rw [← Complex.ofReal_exp, q66, Real.exp_log (by norm_num : 0 < (9:ℝ))]
    norm_num
  rw [q158, q69, h, ← Complex.exp_add, q96, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem q164 (x : ℝ) : q159 x = (q98 x : ℂ) := by
  rw [q159, q163, q57]
  have h : q55 (q96 x : ℂ) = (q97 (q96 x) : ℂ) := by
    simp [q55, q97]
  rw [h, q34]
  unfold q56 q98
  push_cast
  ring

theorem q165 : AnalyticAt ℂ q159 0 := by
  have hd : AnalyticAt ℂ q57 (q158 0) := by
    rw [q160]
    exact q64 (by norm_num) (by rw [q58]; exact Metric.mem_ball_self zero_lt_one)
  exact (analyticAt_const.mul (q161 0)).mul (hd.comp (q161 0))

theorem q166 : q159 0 = 1 := by
  norm_num [q159, q160, q57, q56, q58, q40]

theorem q167 : ∀ᶠ z in 𝓝 (0:ℂ),
    q77 z * deriv (deriv q159) z + q78 z * deriv q159 z +
      q79 z * q159 z = 0 := by
  have hY : Tendsto q158 (𝓝 (0:ℂ)) (𝓝 (9:ℂ)) := by
    simpa [q160] using (q161 0).continuousAt.tendsto
  have hop : ∀ᶠ y in 𝓝 (9:ℂ), AnalyticAt ℂ q57 y :=
    (q64 (by norm_num : (9:ℂ)+3 ≠ 0)
      (by rw [q58]; exact Metric.mem_ball_self zero_lt_one)).eventually_analyticAt
  have hd := hY q65
  have ha := hY hop
  filter_upwards [hd, ha] with z hz hza
  change AnalyticAt ℂ q57 (q158 z) at hza
  change (q158 z*(q158 z-1)*(q158 z-9))*deriv (deriv q57) (q158 z) +
    (3*(q158 z)^2-20*q158 z+9)*deriv q57 (q158 z) + (q158 z-3)*q57 (q158 z) = 0 at hz
  let q : ℂ → ℂ := fun w => (4/3)*q158 w
  have hq (w : ℂ) : HasDerivAt q (-(q66:ℂ)*q w) w := by
    apply ((q162 w).const_mul (4/3:ℂ)).congr_deriv
    dsimp [q]
    ring
  have hq2 : HasDerivAt (fun w => -(q66:ℂ)*q w) ((q66:ℂ)^2*q z) z :=
    ((hq z).const_mul (-(q66:ℂ))).congr_deriv (by ring)
  have hy2 : HasDerivAt (fun w => -(q66:ℂ)*q158 w) ((q66:ℂ)^2*q158 z) z :=
    ((q162 z).const_mul (-(q66:ℂ))).congr_deriv (by ring)
  obtain ⟨h1,h2⟩ := q43 (Eventually.of_forall hq) (Eventually.of_forall q162) hq2 hy2 hza
  change deriv q159 z = _ at h1
  change deriv (deriv q159) z = _ at h2
  have hE : q69 z = q158 z/9 := by unfold q158; ring
  rw [h1,h2]
  unfold q77 q78 q79
  rw [hE]
  unfold q159 q
  linear_combination ((q66:ℂ)^2*(4/3)*(q158 z)^2/9)*hz

private theorem q168 (a : ℂ) :
    q15 (fun z : ℂ => Complex.exp (a*z)) = (PowerSeries.exp ℂ).rescale a := by
  let f : ℂ → ℂ := fun z => Complex.exp (a*z)
  have hd : deriv f = fun z => a*f z := by
    funext z
    have h := ((hasDerivAt_id z).const_mul a).cexp.deriv
    simpa [f, mul_comm] using h
  have hi (n : ℕ) : iteratedDeriv n f = fun z => a^n*f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      rw [deriv_const_mul_field, hd]
      simp [pow_succ]
      ring
  ext n
  change PowerSeries.coeff n (q15 f) = _
  rw [coeff_Taylor, hi n, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [f, div_eq_mul_inv]

private theorem q169 : q15 q69 = (PowerSeries.exp ℂ).rescale (-(q66:ℂ)) :=
  q168 _

private theorem q170 :
    q15 (fun z => q69 z * q69 z) = (PowerSeries.exp ℂ).rescale (-2*(q66:ℂ)) := by
  convert q168 (-2*(q66:ℂ)) using 2
  funext z
  rw [q69, ← Complex.exp_add]
  congr 1
  ring

theorem q171 (a : ℝ) (p : ℝ⟦X⟧) :
    PowerSeries.derivative ℂ ((PowerSeries.map Complex.ofRealHom) (p.rescale a)) =
      C (a:ℂ) * (PowerSeries.map Complex.ofRealHom) ((PowerSeries.derivative ℝ p).rescale a) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
    PowerSeries.coeff_C_mul, Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, pow_succ]
  ring

noncomputable def q172 (c : ℕ → ℝ) : ℂ⟦X⟧ :=
  PowerSeries.map Complex.ofRealHom ((q140 c).rescale q66)

private theorem q173 (j : ℝ) :
    PowerSeries.map Complex.ofRealHom ((q125 j).rescale q66) =
      (PowerSeries.exp ℂ).rescale (-(j:ℂ)*(q66:ℂ)) := by
  ext n
  have he : PowerSeries.coeff n (PowerSeries.exp ℂ) = 1 / (n.factorial:ℂ) := by
    simp [PowerSeries.coeff_exp]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, q126, he,
    Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_pow, div_eq_mul_inv, Complex.ofReal_inv]
  ring

private theorem q174 :
    let m := (PowerSeries.map Complex.ofRealHom).comp (PowerSeries.rescale q66)
    q15 q77 = m q141 ∧ q15 q78 = C (q66:ℂ) * m q142 ∧
      q15 q79 = C ((q66:ℂ)^2) * m q143 := by
  dsimp
  have h1 : AnalyticAt ℂ (fun z => q69 z - 1) 0 := (q70 0).sub analyticAt_const
  have h2 : AnalyticAt ℂ (fun z => 9 * q69 z - 1) 0 := (analyticAt_const.mul (q70 0)).sub analyticAt_const
  have h9 : AnalyticAt ℂ (fun z => (9:ℂ)*q69 z) 0 := analyticAt_const.mul (q70 0)
  have h10 : AnalyticAt ℂ (fun z => (10:ℂ)*q69 z) 0 := analyticAt_const.mul (q70 0)
  have h3 : AnalyticAt ℂ (fun z => (3:ℂ)*q69 z) 0 := analyticAt_const.mul (q70 0)
  have hprod : q15 (fun z => q69 z * q69 z) = q15 q69 * q15 q69 :=
    q17 (q70 0) (q70 0)
  rw [q170] at hprod
  refine ⟨?_, ?_, ?_⟩
  · unfold q77 q141
    erw [q17 h1 h2, q19 (q70 0) analyticAt_const,
      q19 h9 analyticAt_const, q17 analyticAt_const (q70 0), q20, q20]
    simp only [map_add,map_mul,map_sub,map_one,map_ofNat]
    rw [q173, q173]
    norm_num
    rw [q169] at hprod
    rw [q169, show -((2:ℂ)*(q66:ℂ)) = -2*(q66:ℂ) by ring]
    linear_combination -9*hprod
  · unfold q78 q142
    have hQ : AnalyticAt ℂ (fun z => (2:ℂ)-10*q69 z) 0 := analyticAt_const.sub h10
    erw [q17 analyticAt_const hQ, q19 analyticAt_const h10,
      q17 analyticAt_const (q70 0), q20, q20,q20]
    simp only [map_sub,map_mul,map_ofNat,q173,q169]
    norm_num
  · unfold q79 q143
    have hR : AnalyticAt ℂ (fun z => (1:ℂ)-3*q69 z) 0 := analyticAt_const.sub h3
    erw [q17 analyticAt_const hR, q19 analyticAt_const h3,
      q17 analyticAt_const (q70 0), q20, q20,q20]
    simp only [map_sub,map_mul,map_one,map_ofNat,q173,q169]
    norm_num

private theorem q175 {c : ℕ → ℝ} (hc : IsExpansion c) :
    let f := q172 c
    let d := PowerSeries.derivative ℂ
    q15 q77 * d (d f) + q15 q78 * d f + q15 q79 * f = 0 := by
  dsimp
  obtain ⟨hp,hq,hr⟩ := q174
  dsimp at hp hq hr
  have hov := congrArg ((PowerSeries.map Complex.ofRealHom).comp
    (PowerSeries.rescale q66)) (q146 hc)
  simp only [map_add,map_mul,map_zero,RingHom.comp_apply] at hov
  unfold q172
  erw [hp,hq,hr, q171, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero, q171, map_pow]
  linear_combination C (q66:ℂ)^2 * hov

private theorem q176 :
    let f := q15 q159
    let d := PowerSeries.derivative ℂ
    q15 q77 * d (d f) + q15 q78 * d f + q15 q79 * f = 0 := by
  dsimp
  let f := q159
  have hf := q165
  have hp := q80 0
  have hq : AnalyticAt ℂ q78 0 := by
    unfold q78
    exact analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul (q70 0)))
  have hr : AnalyticAt ℂ q79 0 := by
    unfold q79
    exact analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul (q70 0)))
  have ho := q16 (q167 : (fun z => q77 z * deriv (deriv q159) z +
    q78 z * deriv q159 z + q79 z * q159 z) =ᶠ[𝓝 0] (fun _ => 0))
  erw [q18 ((hp.mul hf.deriv.deriv).add (hq.mul hf.deriv)) (hr.mul hf),
    q18 (hp.mul hf.deriv.deriv) (hq.mul hf.deriv), q17 hp hf.deriv.deriv,
    q17 hq hf.deriv, q17 hr hf, q22, q22, q20, map_zero] at ho
  exact ho

end A274600

namespace A274600

open OMA.S_oeis_a274600

theorem q177 (P Q R f : ℂ⟦X⟧)
    (hP : PowerSeries.coeff 0 P = 0)
    (hQ : PowerSeries.coeff 0 Q = PowerSeries.coeff 1 P)
    (hR : PowerSeries.coeff 1 P ≠ 0)
    (h₀ : PowerSeries.coeff 0 f = 0)
    (h : P * PowerSeries.derivative ℂ (PowerSeries.derivative ℂ f) +
      Q * PowerSeries.derivative ℂ f + R * f = 0) : f = 0 := by
  let D := PowerSeries.derivative ℂ
  ext k
  simp only [map_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact h₀
    | succ n =>
      have hR0 : PowerSeries.coeff n (R*f) = 0 := by
        rw [PowerSeries.coeff_mul]
        apply sum_eq_zero
        intro p hp
        rw [ih p.2 (by have := mem_antidiagonal.mp hp; omega), mul_zero]
      have hQ0 : PowerSeries.coeff n (Q*D f) =
          PowerSeries.coeff 0 Q * (((n:ℂ)+1)*PowerSeries.coeff (n+1) f) := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0,n)]
        · simp [D, PowerSeries.coeff_derivative, mul_comm]
        · intro p hp hpne
          have hlt : p.2 < n := by
            rcases p with ⟨i,j⟩
            have hsum := mem_antidiagonal.mp hp
            dsimp at hsum ⊢
            by_contra! hbad
            exact hpne (Prod.ext (by dsimp; omega) (by dsimp; omega))
          simp [D, PowerSeries.coeff_derivative, ih _ (by omega : p.2+1 < n+1)]
        · simp
      have hP0 : PowerSeries.coeff n (P*D (D f)) =
          PowerSeries.coeff 1 P * ((n:ℂ)*((n:ℂ)+1)*PowerSeries.coeff (n+1) f) := by
        cases n with
        | zero =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, zero_mul]
          simp
        | succ n =>
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1,n)]
          · simp only [D, PowerSeries.coeff_derivative, Nat.cast_succ]
            ring
          · intro p hp hpne
            rcases p with ⟨i,j⟩
            have hsum := mem_antidiagonal.mp hp
            dsimp at hsum
            by_cases hi : i = 0
            · simp [hi, hP]
            · have hi' : 1 < i := by
                by_contra! hbad
                exact hpne (by congr <;> omega)
              simp [D, PowerSeries.coeff_derivative, ih _ (by omega : j+1+1 < n+1+1)]
          · simp [HasAntidiagonal.mem_antidiagonal, Nat.add_comm]
      have heq := congrArg (PowerSeries.coeff n) h
      change PowerSeries.coeff n (P*D (D f)+Q*D f+R*f) = _ at heq
      rw [map_add, map_add, hP0, hQ0, hR0, add_zero, hQ, map_zero] at heq
      have hf : (PowerSeries.coeff 1 P * ((n:ℂ)+1)^2) * PowerSeries.coeff (n+1) f = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hR
        (pow_ne_zero 2 (by exact_mod_cast (Nat.succ_ne_zero n))))

noncomputable def q178 (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  q66^n * (q109 c n / (n.factorial : ℝ))

theorem q179 {c : ℕ → ℝ} (hc : IsExpansion c) (n : ℕ) :
    PowerSeries.coeff n (q15 q159) = (q178 c n : ℂ) := by
  let p := q15 q159
  let q := q172 c
  have heq : ∀ i : ℕ, PowerSeries.coeff i q = (q178 c i : ℂ) := by
    intro i
    simp [q, q172, q140, q178, PowerSeries.coeff_map, PowerSeries.coeff_rescale]
  have hp0 : PowerSeries.coeff 0 (q15 q77) = 0 := by simp [q77, q71]
  have hP1 : PowerSeries.coeff 1 (q15 q77) = -8*(q66:ℂ) := by
    simp [iteratedDeriv_succ', q81, q77, q78, q71]
    ring
  have hQ0 : PowerSeries.coeff 0 (q15 q78) = -8*(q66:ℂ) := by
    simp [q78, q71]
    ring
  have hL : (q66:ℂ) ≠ 0 := by exact_mod_cast q67.ne'
  have hf0 : PowerSeries.coeff 0 (p-q) = 0 := by
    rw [map_sub, heq]
    simp [p, q166, q178, q109, q157 hc]
  have hpq := q177 (q15 q77) (q15 q78) (q15 q79) (p-q)
    hp0 (hQ0.trans hP1.symm) (by rw [hP1]; exact mul_ne_zero (by norm_num) hL) hf0 (by
      have hp := q176
      have hq := q175 hc
      dsimp at hp hq
      simp only [map_sub, mul_sub]
      linear_combination hp - hq)
  change PowerSeries.coeff n p = _
  rw [sub_eq_zero.mp hpq]
  exact heq n

theorem q180 {c : ℕ → ℝ} (hc : IsExpansion c) :
    Tendsto (fun n : ℕ => (n:ℝ)*q178 c n) atTop (𝓝 (1/(Real.pi*Real.sqrt 3))) := by
  obtain ⟨d,hd⟩ := q87 q165 q167
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*q178 c n) atTop (𝓝 d.re) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hd
    simpa [Function.comp_def, q179 hc] using h
  let s : FormalMultilinearSeries ℂ ℂ ℂ := ofScalars ℂ (fun n => (q178 c n : ℂ))
  have hs : 1 ≤ s.radius := by
    have hnorm := hd.norm
    have hbound := hnorm.eventually_lt_const (show ‖d‖ < ‖d‖+1 by linarith)
    apply s.le_radius_of_eventually_le (‖d‖+1) (r := 1)
    filter_upwards [hbound, eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn0
    calc
      _ = ‖(q178 c n : ℂ)‖ := by simp [s]
      _ ≤ (n:ℝ)*‖(q178 c n : ℂ)‖ := by
        simpa using mul_le_mul_of_nonneg_right hn' (norm_nonneg (q178 c n : ℂ))
      _ ≤ ‖d‖+1 := by simpa [norm_mul, q179 hc] using hn.le
  have hsF : HasFPowerSeriesAt s.sum s 0 :=
    (s.hasFPowerSeriesOnBall (zero_lt_one.trans_le hs)).hasFPowerSeriesAt
  have hbF : HasFPowerSeriesAt q159 s 0 := by
    simpa only [q179 hc] using q24 q165
  have hbEq : s.sum =ᶠ[𝓝 (0:ℂ)] q159 := by
    have h1 := hasFPowerSeriesAt_iff.mp hsF
    have h2 := hasFPowerSeriesAt_iff.mp hbF
    filter_upwards [h1,h2] with z hz hw
    simpa using hz.unique hw
  let S := Complex.ofReal '' Ico (0:ℝ) 1
  have hS : IsPreconnected S := (convex_Ico (0:ℝ) 1).isPreconnected.image _
    Complex.continuous_ofReal.continuousOn
  have hS0 : (0:ℂ) ∈ S := ⟨0,⟨le_rfl, zero_lt_one⟩,by simp⟩
  have hbA : AnalyticOnNhd ℂ q159 S := by
    rintro z ⟨x,hx,rfl⟩
    have hy := q100 hx.2
    have hp : 0 < q96 x + 3 := by linarith
    have ha := q102 hy
    have hA : AnalyticAt ℂ q57 (q158 (x:ℂ)) := by
      rw [q163]
      apply q64
      · exact_mod_cast hp.ne'
      · rw [Metric.mem_ball, dist_zero_right, show q55 (q96 x : ℂ) =
          (q97 (q96 x) : ℂ) by simp [q55, q97],
          Complex.norm_real, Real.norm_of_nonneg ha.1]
        exact ha.2
    exact (analyticAt_const.mul (q161 x)).mul (hA.comp (q161 x))
  have hsA : AnalyticOnNhd ℂ s.sum S := by
    rintro z ⟨x,hx,rfl⟩
    apply FormalMultilinearSeries.analyticOnNhd
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hx.1]
    exact (ENNReal.ofReal_lt_one.mpr hx.2).trans_le hs
  have heq := hsA.eqOn_of_preconnected_of_eventuallyEq hbA hS hS0 hbEq
  have heqR : (fun x : ℝ => ∑' n, q178 c n*x^n) =ᶠ[𝓝[<] (1:ℝ)] q98 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    apply Complex.ofReal_injective
    rw [← q164, ← heq (show (x:ℂ) ∈ S from ⟨x,⟨hx.1.le,hx.2⟩,rfl⟩)]
    rw [Complex.ofReal_tsum, show s.sum (x:ℂ) = ∑' n, (q178 c n : ℂ)*(x:ℂ)^n by
      change ofScalarsSum (fun n => (q178 c n : ℂ)) (x:ℂ) = _
      simp [ofScalars_sum_eq, smul_eq_mul]]
    simp
  have hlog := q14 (by
    simpa [Function.comp_def] using ht.comp (tendsto_add_atTop_nat 1))
  rw [tendsto_congr' (heqR.fun_div EventuallyEq.rfl)] at hlog
  rwa [tendsto_nhds_unique hlog q104] at ht

end A274600

open A274600

theorem OMA.solution : type_of% @OMA.S_oeis_a274600.main := by
  intro c hc
  have hL : q66 = 2 * Real.log 3 := by
    rw [q66, show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
  have hK : 0 < Real.pi * Real.sqrt 3 := by positivity
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := (q180 hc).mul_const (Real.pi * Real.sqrt 3)
  rw [one_div_mul_cancel hK.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  simp only [q178, q109, hL, Nat.succ_sub_one, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, Pi.div_apply]
  have hbase : (2:ℝ)*Real.log 3 = 4/(2/Real.log 3) := by field_simp; ring
  rw [hbase, div_pow]
  field_simp

end
