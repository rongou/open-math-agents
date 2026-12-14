import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2
(`cor:universal-length-bound` + `U_n ≤ 2π + 2n` for `6 ≤ n` with unit critical values)

Splits `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2` cleanly into four verified analytical leaves (< 512 KiB each):
- `H1`: Möbius deformation family `P r t` and `k = 0` Parseval bound (`eq:new-parseval`).
- `H2`: Fryntov–Nazarov local maximality near `X ^ n - 1` (`lem:local-model`).
- `H3`: Excess-length vanishing as `r → 1⁻` from `H2` (`lem:critical-compactness` + `PolyBound`).
- `H4`: Hypergeometric connection (`lem:hypergeometric-connection` + `L(X^n - 1)`) and the
  universal upper bound `-Γ(-1/n) / Γ((1 - 1/n)/2)² ≤ n / π`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

open Polynomial MeasureTheory Set Filter Complex Erdos114
open scoped Real ENNReal

section Helpers

private lemma coeff_X_sub_C_pow_sub_one (n : ℕ) (hn : 1 ≤ n) (ξ : ℂ) :
    ((X - C ξ) ^ n).coeff (n - 1) = -(n : ℂ) * ξ := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 1 + 1) - 1 = k + 1 := rfl
      rw [h1, pow_succ, coeff_mul_X_sub_C]
      have hlead : ((X - C ξ) ^ (k + 1)).coeff (k + 1) = 1 := by
        have hm : ((X - C ξ) ^ (k + 1)).Monic := (monic_X_sub_C ξ).pow (k + 1)
        have hd : ((X - C ξ) ^ (k + 1)).natDegree = k + 1 := by
          rw [natDegree_pow, natDegree_X_sub_C, mul_one]
        simpa [hd] using hm.coeff_natDegree
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih
      rw [hih, hlead]
      push_cast
      ring

private lemma exists_centered_same_critVals_and_length {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    ∃ p_c : ℂ[X], p_c.Monic ∧ p_c.natDegree = n ∧ p_c.coeff (n - 1) = 0 ∧
      lemniscateLength p_c = lemniscateLength p ∧
      (∀ y, p_c.derivative.IsRoot y → ∃ x, p.derivative.IsRoot x ∧ p_c.eval y = p.eval x) := by
  let c : ℂ := -p.coeff (n - 1) / (n : ℂ)
  let p_c : ℂ[X] := p.comp (X + C c)
  have hXc_monic : (X + C c).Monic := monic_X_add_C c
  have hXc_deg : (X + C c).natDegree = 1 := natDegree_X_add_C c
  have hpc_deg : p_c.natDegree = n := by
    rw [natDegree_comp, hd, hXc_deg, mul_one]
  have hpc_monic : p_c.Monic := by
    rw [Monic, leadingCoeff_comp (by rw [hXc_deg]; exact one_ne_zero), hm.leadingCoeff, one_mul,
      hXc_monic.leadingCoeff, one_pow]
  have hpc_coeff : p_c.coeff (n - 1) = 0 := by
    have hsum_coeff : p_c.coeff (n - 1) = p.coeff (n - 1) + (n : ℂ) * c := by
      have hp_eq : p = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ k := by
        rw [← hd]; exact as_sum_range_C_mul_X_pow p
      have hpc_eq : p_c = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X + C c) ^ k := by
        conv_lhs => rw [show p_c = p.comp (X + C c) from rfl, hp_eq]
        simp [sum_comp, mul_comp, pow_comp]
      rw [hpc_eq, finsetSum_coeff]
      simp_rw [coeff_C_mul]
      have hsplit : Finset.range (n + 1) =
          insert n (insert (n - 1) (Finset.range (n - 1))) := by
        have h1 : Finset.range (n + 1) = insert n (Finset.range n) := Finset.range_add_one
        have h2 : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          exact Finset.range_add_one
        rw [h1, h2]
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hrest : ∑ x ∈ Finset.range (n - 1), p.coeff x * ((X + C c) ^ x).coeff (n - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_range] at hx
        have hdeg_lt : ((X + C c) ^ x).natDegree < n - 1 := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]; exact hx
        rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
      rw [hrest, add_zero]
      have hlead_p : p.coeff n = 1 := by rw [← hd, ← leadingCoeff, hm.leadingCoeff]
      have hXc_sub : ((X + C c) ^ n).coeff (n - 1) = (n : ℂ) * c := by
        have h := coeff_X_sub_C_pow_sub_one n (by omega) (-c)
        simpa [sub_neg_eq_add] using h
      have hXc_top : ((X + C c) ^ (n - 1)).coeff (n - 1) = 1 := by
        have hm' : ((X + C c) ^ (n - 1)).Monic := (monic_X_add_C c).pow (n - 1)
        have hd' : ((X + C c) ^ (n - 1)).natDegree = n - 1 := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]
        simpa [hd'] using hm'.coeff_natDegree
      rw [hlead_p, one_mul, hXc_sub, hXc_top, mul_one, add_comm]
    rw [hsum_coeff]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c]
    field_simp [hn0]
    ring
  have hpc_len : lemniscateLength p_c = lemniscateLength p := by
    let e : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight c
    have hset : lemniscate p_c = e ⁻¹' lemniscate p := by
      ext z
      change ‖p_c.eval z‖ = 1 ↔ ‖p.eval (z + c)‖ = 1
      simp [p_c, eval_comp]
    rw [lemniscateLength, lemniscateLength, hset, e.hausdorffMeasure_preimage]
  refine ⟨p_c, hpc_monic, hpc_deg, hpc_coeff, hpc_len, fun y hy => ?_⟩
  refine ⟨y + c, ?_, by simp [p_c, eval_comp]⟩
  have hder : p_c.derivative = p.derivative.comp (X + C c) := by
    simp [p_c, derivative_comp]
  rw [hder] at hy
  simpa [IsRoot, eval_comp] using hy

end Helpers

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2;
  ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ = 1) →
    ∃ P : ℝ → ℝ → ℂ[X],
      lemniscateLength Q ≠ ⊤ ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          (∀ y : ℂ, (P r t).derivative.IsRoot y → ∃ z : ℂ, Q.derivative.IsRoot z ∧
            (P r t).eval y = (Q.eval z - (r : ℂ) * cexp (-(t : ℂ) * I)) /
              (1 - (r : ℂ) * cexp ((t : ℂ) * I) * Q.eval z))) ∧
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π)) ∧
        (lemniscateLength Q).toReal ≤
          2 * π + (1 - r ^ 2) ^ (-x) *
            ((1 / (2 * π)) * ∫ t in Ioo 0 (2 * π), (lemniscateLength (P r t)).toReal) -
          2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 *
            (r ^ 2) ^ j)

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c‖ = 1) →
      (∀ j < n - 1, ‖p.coeff j - (X ^ n - 1 : ℂ[X]).coeff j‖ < ε) →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1)

def H3 : Prop :=
  (∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ c : ℂ, p.derivative.IsRoot c → ‖p.eval c‖ = 1) →
      (∀ j < n - 1, ‖p.coeff j - (X ^ n - 1 : ℂ[X]).coeff j‖ < ε) →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1)) →
  ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n;
  ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n → Q.coeff (n - 1) = 0 →
    (∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ = 1) →
    ∀ P : ℝ → ℝ → ℂ[X],
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
          ∀ y : ℂ, (P r t).derivative.IsRoot y → ∃ z : ℂ, Q.derivative.IsRoot z ∧
            (P r t).eval y = (Q.eval z - (r : ℂ) * cexp (-(t : ℂ) * I)) /
              (1 - (r : ℂ) * cexp ((t : ℂ) * I) * Q.eval z)) ∧
        IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π))) →
      Tendsto (fun r : ℝ => ∫ t in Ioo 0 (2 * π),
          max 0 ((1 - r ^ 2) ^ (-x) *
            ((lemniscateLength (P r t)).toReal -
              (lemniscateLength (X ^ n - 1)).toReal)))
        (nhdsWithin 1 (Iio 1)) (nhds 0)

def H4 : Prop :=
  (∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n; let a : ℝ := (1 + x) / 2; let b : ℝ := (1 - x) / 2;
  Tendsto (fun u : ℝ =>
      (1 - u) ^ (-x) * (lemniscateLength (X ^ n - 1)).toReal -
      2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 * u ^ j)
    (nhdsWithin 1 (Iio 1))
    (nhds (-2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2))) ∧
  (∀ n : ℕ, 2 ≤ n →
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ (n : ℝ) / π)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hn Q hQm hQd hQcv
  obtain ⟨q, hqm, hqd, hqc, hqlen, hq_crit⟩ :=
    exists_centered_same_critVals_and_length (by omega : 2 ≤ n) hQm hQd
  have hqcv : ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1 := fun z hz => by
    obtain ⟨x, hx, heq⟩ := hq_crit z hz
    rw [heq]
    exact hQcv x hx
  set x : ℝ := 1 / (n : ℝ)
  set a : ℝ := (1 + x) / 2
  set b : ℝ := (1 - x) / 2
  set L₀ : ℝ := (lemniscateLength (X ^ n - 1)).toReal
  set U : ℝ := 2 * π - 2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2
  obtain ⟨P, hq_fin, hP_all⟩ := h1 n hn q hqm hqd hqc hqcv
  have hq_le_U : (lemniscateLength q).toReal ≤ U := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hHyp := h4.1 n (by omega : 3 ≤ n)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hHyp (ε / 2) (half_pos hε)
    have hLoc := h3 h2 n (by omega : 3 ≤ n) q hqm hqd hqc hqcv P fun r hr =>
      ⟨(hP_all r hr).1, (hP_all r hr).2.1⟩
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLoc (π * ε) (mul_pos Real.pi_pos hε)
    set r₁ : ℝ := max (1 / 2 : ℝ) (1 - δ₁ / 2)
    set r₂ : ℝ := max (1 / 2 : ℝ) (1 - δ₂ / 2)
    have hr₁_mem : r₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    have hr₂_mem : r₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
    set r_max : ℝ := max r₁ r₂
    set r : ℝ := (r_max + 1) / 2
    have hr_max_lt1 : r_max < 1 := max_lt hr₁_mem.2 hr₂_mem.2
    have hr_gt1 : r₁ < r := by
      have : r₁ ≤ r_max := le_max_left _ _
      dsimp only [r]; linarith
    have hr_gt2 : r₂ < r := by
      have : r₂ ≤ r_max := le_max_right _ _
      dsimp only [r]; linarith
    have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hr₁_mem.1 hr_gt1, by
      dsimp only [r]; linarith⟩
    have hr2_lt : r ^ 2 < 1 := by nlinarith [hr_mem.1, hr_mem.2]
    have hr2_dist1 : dist (r ^ 2) 1 < δ₁ := by
      have hgt : 1 - δ₁ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr_gt1
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      nlinarith [hr_mem.2, hgt]
    have hHyp_r := hδ₁ hr2_lt hr2_dist1
    rw [Real.dist_eq] at hHyp_r
    have hHyp_ub :
        (1 - r ^ 2) ^ (-x) * L₀ -
        2 * π * ∑' j : ℕ, ((∏ i ∈ Finset.range j, (a + (i : ℝ))) / (j.factorial : ℝ)) ^ 2 *
          (r ^ 2) ^ j ≤
        -2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2 + ε / 2 := by
      linarith [(abs_lt.mp hHyp_r).2]
    have hr_dist2 : dist r 1 < δ₂ := by
      have hgt : 1 - δ₂ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr_gt2
      rw [Real.dist_eq, abs_of_neg (by linarith [hr_mem.2])]
      linarith
    have hLoc_r := hδ₂ hr_mem.2 hr_dist2
    rw [Real.dist_eq, sub_zero] at hLoc_r
    have hLoc_ub :
        ∫ t in Ioo (0 : ℝ) (2 * π), max 0 ((1 - r ^ 2) ^ (-x) *
          ((lemniscateLength (P r t)).toReal - L₀)) ≤ π * ε :=
      (le_abs_self _).trans hLoc_r.le
    have hP_int : IntegrableOn (fun t => (lemniscateLength (P r t)).toReal) (Ioo 0 (2 * π)) :=
      (hP_all r hr_mem).2.1
    have hfin_vol : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * π))) :=
      ⟨by simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    have hdiff_int : IntegrableOn
        (fun t => (1 - r ^ 2) ^ (-x) * ((lemniscateLength (P r t)).toReal - L₀))
        (Ioo (0 : ℝ) (2 * π)) :=
      (hP_int.sub (integrable_const L₀)).const_mul _
    have hmax_int : IntegrableOn
        (fun t => max 0 ((1 - r ^ 2) ^ (-x) * ((lemniscateLength (P r t)).toReal - L₀)))
        (Ioo (0 : ℝ) (2 * π)) :=
      (integrable_const (0 : ℝ)).sup hdiff_int
    have hmono_int :
        ∫ t in Ioo (0 : ℝ) (2 * π), (1 - r ^ 2) ^ (-x) * ((lemniscateLength (P r t)).toReal - L₀) ≤
        π * ε :=
      (setIntegral_mono_on hdiff_int hmax_int measurableSet_Ioo fun _ _ => le_max_right _ _).trans hLoc_ub
    have hpi_pos : (0 : ℝ) < 2 * π := by positivity
    have hInt_eq :
        (1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (1 - r ^ 2) ^ (-x) *
          ((lemniscateLength (P r t)).toReal - L₀) =
        (1 - r ^ 2) ^ (-x) *
          ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (lemniscateLength (P r t)).toReal) -
        (1 - r ^ 2) ^ (-x) * L₀ := by
      rw [integral_const_mul, integral_sub hP_int (integrable_const L₀), setIntegral_const, smul_eq_mul]
      have hvol : volume.real (Ioo (0 : ℝ) (2 * π)) = 2 * π := by
        rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hpi_pos.le]
      rw [hvol]
      field_simp [hpi_pos.ne']
    have hmean_ub :
        (1 - r ^ 2) ^ (-x) *
          ((1 / (2 * π)) * ∫ t in Ioo (0 : ℝ) (2 * π), (lemniscateLength (P r t)).toReal) -
        (1 - r ^ 2) ^ (-x) * L₀ ≤ ε / 2 := by
      rw [← hInt_eq]
      have h1 := mul_le_mul_of_nonneg_left hmono_int (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
      have h2 : (1 / (2 * π)) * (π * ε) = ε / 2 := by field_simp [Real.pi_pos.ne']
      exact h1.trans_eq h2
    have hParseval := (hP_all r hr_mem).2.2
    have hneg : -2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2 =
        -(2 * π * Real.Gamma (-x) / Real.Gamma b ^ 2) := by ring
    rw [hneg] at hHyp_ub
    dsimp only [x, a, b, L₀, U] at hParseval hmean_ub hHyp_ub ⊢
    linarith
  have hU_bd : U ≤ 2 * π + 2 * (n : ℝ) := by
    have hsq := h4.2 n (by omega : 2 ≤ n)
    have hmul := mul_le_mul_of_nonneg_left hsq Real.two_pi_pos.le
    have hpi_ne : π ≠ 0 := Real.pi_ne_zero
    have heq1 : U = 2 * π + 2 * π * (-(Real.Gamma (-x) / Real.Gamma b ^ 2)) := by
      dsimp only [U, x, b]; ring
    have heq2 : 2 * π * ((n : ℝ) / π) = 2 * (n : ℝ) := by field_simp [hpi_ne]
    linarith
  rw [← hqlen, ← ENNReal.ofReal_toReal hq_fin]
  exact ENNReal.ofReal_le_ofReal (hq_le_U.trans hU_bd)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
