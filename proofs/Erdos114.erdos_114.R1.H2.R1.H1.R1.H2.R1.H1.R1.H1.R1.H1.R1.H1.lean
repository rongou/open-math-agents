import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace Erdos114NewParsevalH1

open Polynomial MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal Pointwise

private lemma monic_eval_div_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z / z ^ n - 1‖ ≤ (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n hz_ne
  have heval : p.eval z = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) + z ^ n := by
    rw [Polynomial.eval_eq_sum_range, hdp, Finset.sum_range_succ]
    have hlc : p.coeff n = 1 := by
      simpa [Polynomial.leadingCoeff, hdp] using hp.leadingCoeff
    rw [hlc, one_mul]
  have hsub : p.eval z / z ^ n - 1 = (∑ k ∈ Finset.range n, p.coeff k * z ^ k) / z ^ n := by
    rw [heval, add_div, div_self hzn_ne, add_sub_cancel_right]
  rw [hsub, norm_div, norm_pow]
  have hsum : ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ ≤
      (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, ‖p.coeff k‖ * ‖z‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_pow]
          have hk_le : k ≤ n - 1 := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hk_le) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1) := by
          rw [Finset.sum_mul]
  have hpow : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  calc ‖∑ k ∈ Finset.range n, p.coeff k * z ^ k‖ / ‖z‖ ^ n
      ≤ ((∑ k ∈ Finset.range n, ‖p.coeff k‖) * ‖z‖ ^ (n - 1)) / (‖z‖ ^ (n - 1) * ‖z‖) := by
        rw [← hpow]
        exact div_le_div_of_nonneg_right hsum (pow_nonneg hz_pos.le n)
    _ = (∑ k ∈ Finset.range n, ‖p.coeff k‖) / ‖z‖ := by
        have hne : ‖z‖ ^ (n - 1) ≠ 0 := pow_ne_zero _ hz_pos.ne'
        field_simp [hne, hz_pos.ne']

private lemma circle_power_series_energy {b : ℕ → ℂ} (hb : Summable (fun k => ‖b k‖))
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun k : ℕ => b k * z ^ k) (g z)) :
    HasSum (fun k => ‖b k‖ ^ 2) (Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 1) := by
  classical
  let P (N : ℕ) : ℂ[X] := ∑ k ∈ Finset.range N, Polynomial.monomial k (b k)
  have hcf (N k : ℕ) : (P N).coeff k = if k < N then b k else 0 := by
    simp [P, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  have hEva (N : ℕ) (z : ℂ) : (P N).eval z = ∑ k ∈ Finset.range N, b k * z ^ k := by
    simp [P, Polynomial.eval_finsetSum]
  have hpol (N : ℕ) : Real.circleAverage (fun z => ‖(P N).eval z‖ ^ 2) 0 1 =
      ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := by
    rw [← Polynomial.sum_sq_norm_coeff_eq_circleAverage]
    have hs : (P N).support ⊆ Finset.range N := by
      intro k hk; by_contra h
      exact (Polynomial.mem_support_iff.mp hk) (by simp [hcf, Finset.mem_range.mpr.mt h])
    calc ∑ k ∈ (P N).support, ‖(P N).coeff k‖ ^ 2
        = ∑ k ∈ Finset.range N, ‖(P N).coeff k‖ ^ 2 := Finset.sum_subset hs
          (fun k _ hk => by simp [Polynomial.notMem_support_iff.mp hk])
      _ = ∑ k ∈ Finset.range N, ‖b k‖ ^ 2 := Finset.sum_congr rfl (fun k hk => by rw [hcf, if_pos (Finset.mem_range.mp hk)])
  let W := circleMap 0 1
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hw (t : ℝ) : ‖W t‖ = 1 := by simp [W, circleMap_zero]
  have hc (N : ℕ) : Continuous (fun t : ℝ => ‖(P N).eval (W t)‖ ^ 2) := by dsimp [W]; fun_prop
  have hbnd (N : ℕ) (t : ℝ) : ‖(P N).eval (W t)‖ ≤ ∑' k, ‖b k‖ := by
    rw [hEva]; apply (norm_sum_le ..).trans
    simpa [norm_mul, norm_pow, hw] using hb.sum_le_tsum (Finset.range N) (fun k _ => norm_nonneg _)
  have H : Tendsto (fun N => ∫ t, ‖(P N).eval (W t)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ t, ‖g (W t)‖ ^ 2 ∂μ)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (∑' k, ‖b k‖) ^ 2)
      (fun N => (hc N).aestronglyMeasurable) (integrable_const _)
    · intro N; exact ae_of_all μ fun t => by simp; gcongr; exact hbnd N t
    · exact ae_of_all μ fun t => by
        simpa only [hEva] using ((hg (W t) (hw t)).tendsto_sum_nat.norm.pow 2)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _) _).mpr
  simp_rw [← hpol]
  simpa only [Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul] using
    H.const_mul (2 * Real.pi)⁻¹

section MobiusFamilyBase
open Matrix DualNumber TrivSqZeroExt Metric

section PolyAndCompanion

noncomputable def polyOf {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  X ^ n + ∑ k : Fin (n - 1), C (a k) * X ^ (k : ℕ)

def coeffsOf (n : ℕ) (p : ℂ[X]) : Fin (n - 1) → ℂ :=
  fun k => p.coeff k

lemma coeff_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    (polyOf a).coeff k =
      if k = n then 1
      else if h : k < n - 1 then a ⟨k, h⟩
      else 0 := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkn : k = n
  · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hne : k ≠ (x : ℕ) := by omega
      simp [hne]
    rw [if_pos hkn, hsum, add_zero, if_pos hkn]
  · by_cases hk : k < n - 1
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = a ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx
          have hne : k ≠ (x : ℕ) := fun h => hx (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_pos hk]
    · have hsum : (∑ x : Fin (n - 1), if k = (x : ℕ) then a x else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hne : k ≠ (x : ℕ) := by omega
        simp [hne]
      rw [if_neg hkn, zero_add, hsum, if_neg hkn, dif_neg hk]

lemma natDegree_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_polyOf hn]
    have h1 : k ≠ n := by omega
    have h2 : ¬ k < n - 1 := by omega
    simp [h1, h2]
  · apply le_natDegree_of_ne_zero
    rw [coeff_polyOf hn]
    simp

lemma monic_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOf hn, coeff_polyOf hn]
  simp

lemma coeff_sub_one_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (polyOf a).coeff (n - 1) = 0 := by
  rw [coeff_polyOf hn]
  have h1 : n - 1 ≠ n := by omega
  simp [h1]

lemma polyOf_coeffsOf {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0) :
    polyOf (coeffsOf n p) = p := by
  apply Polynomial.ext
  intro k
  rw [coeff_polyOf hn]
  by_cases hkn : k = n
  · subst hkn
    simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < n - 1
    · simp [hkn, hk, coeffsOf]
    · by_cases hk1 : k = n - 1
      · subst hk1
        simp [hkn, hc]
      · have hgt : p.natDegree < k := by omega
        simp [hkn, hk, coeff_eq_zero_of_natDegree_lt hgt]

lemma coeffsOf_polyOf {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    coeffsOf n (polyOf a) = a := by
  ext k
  simp only [coeffsOf, coeff_polyOf hn]
  have h1 : (k : ℕ) ≠ n := by omega
  simp [h1, k.isLt]

noncomputable def monicDeriv (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ)⁻¹) * derivative p

lemma natDegree_derivative_of_monic {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).natDegree = n - 1 := by
  apply le_antisymm
  · rw [← hd]; exact natDegree_derivative_le p
  · apply le_natDegree_of_ne_zero
    rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul]
    rw [hd]
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      have : (n - 1) + 1 = n := by omega
      exact_mod_cast this
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (by omega)

lemma leadingCoeff_derivative_of_monic {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (derivative p).leadingCoeff = (n : ℂ) := by
  rw [leadingCoeff, natDegree_derivative_of_monic hn hm hd, coeff_derivative,
    Nat.sub_add_cancel (by omega : 1 ≤ n), ← hd, hm.coeff_natDegree, one_mul, hd]
  have : (n - 1) + 1 = n := by omega
  exact_mod_cast this

lemma monicDeriv_eq_mul_inv_leadingCoeff {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    monicDeriv n p = derivative p * C (derivative p).leadingCoeff⁻¹ := by
  rw [monicDeriv, leadingCoeff_derivative_of_monic hn hm hd, mul_comm]

lemma monic_monicDeriv {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).Monic := by
  rw [monicDeriv_eq_mul_inv_leadingCoeff hn hm hd]
  have hne : derivative p ≠ 0 := by
    intro h
    have hlc := leadingCoeff_derivative_of_monic hn hm hd
    rw [h, leadingCoeff_zero] at hlc
    exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hlc.symm
  exact monic_mul_leadingCoeff_inv hne

lemma natDegree_monicDeriv {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) :
    (monicDeriv n p).natDegree = n - 1 := by
  rw [monicDeriv, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)))]
  exact natDegree_derivative_of_monic hn hm hd

lemma coeff_monicDeriv {n : ℕ} (p : ℂ[X]) (k : ℕ) :
    (monicDeriv n p).coeff k = (n : ℂ)⁻¹ * (p.coeff (k + 1) * ((k + 1 : ℕ) : ℂ)) := by
  rw [monicDeriv, coeff_C_mul, coeff_derivative]
  push_cast
  rfl

def companion {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = m then -g.coeff i
    else if (i : ℕ) = (j : ℕ) + 1 then 1
    else 0

lemma companion_mulVec_single {R : Type*} [CommRing R] {m : ℕ} (g : R[X])
    (k : ℕ) (hk : k + 1 < m) :
    companion m g *ᵥ Pi.single ⟨k, by omega⟩ (1 : R) = Pi.single ⟨k + 1, hk⟩ 1 := by
  ext i
  simp only [mulVec, dotProduct, companion, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨k, by omega⟩]
  · have hne : k + 1 ≠ m := by omega
    simp only [hne, ite_false, ite_true, mul_one]
    by_cases hi : (i : ℕ) = k + 1
    · have hfi : i = ⟨k + 1, hk⟩ := Fin.ext hi
      subst hfi; simp
    · have hfi : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congr_arg Fin.val h)
      simp [hi, hfi]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma companion_pow_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    ∀ (k : ℕ) (hk : k < m),
      (companion m g ^ k) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = Pi.single ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    exact companion_mulVec_single g k hk

lemma companion_pow_m_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (g : R[X]) :
    (companion m g ^ m) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => -g.coeff i := by
  have hpow : companion m g ^ m = companion m g * companion m g ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hpow, ← mulVec_mulVec, companion_pow_mulVec_zero hm g (m - 1) (by omega)]
  ext i
  simp only [mulVec, dotProduct, companion, of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · have h1 : m - 1 + 1 = m := by omega
    simp [h1]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma aeval_companion_self_mulVec_zero {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    (aeval (companion m g) g) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = 0 := by
  have hg_eq : g = X ^ m + ∑ k : Fin m, C (g.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkm : k = m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [hsum, add_zero, if_pos hkm, hkm, ← hg_deg, hg_monic.coeff_natDegree]
    · by_cases hk : k < m
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = g.coeff k := by
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [if_neg hkm, zero_add, hsum]
      · have hsum : (∑ x : Fin m, if k = (x : ℕ) then g.coeff x else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
        rw [hsum, add_zero, if_neg hkm, coeff_eq_zero_of_natDegree_lt (by omega)]
  have h1 := congr_arg (fun q => aeval (companion m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hg_eq
  rw [h1]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [add_mulVec, sum_mulVec]
  rw [companion_pow_m_mulVec_zero hm g]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (g.coeff k) * companion m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then g.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma aeval_companion_of_natDegree_lt {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (g : R[X]) {r : R[X]} (hr : r.natDegree < m) :
    (aeval (companion m g) r) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) = fun i : Fin m => r.coeff i := by
  have hr_eq : r = ∑ k : Fin m, C (r.coeff k) * X ^ (k : ℕ) := by
    apply Polynomial.ext
    intro k
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro x _; simp [show k ≠ (x : ℕ) by omega]
  have h1 := congr_arg (fun q => aeval (companion m g) q *ᵥ Pi.single ⟨0, hm⟩ (1 : R)) hr_eq
  rw [h1]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [sum_mulVec]
  ext i
  simp only [Finset.sum_apply]
  have hterm : ∀ k : Fin m,
      ((algebraMap R (Matrix (Fin m) (Fin m) R) (r.coeff k) * companion m g ^ (k : ℕ)) *ᵥ
        Pi.single ⟨0, hm⟩ (1 : R)) i = if i = k then r.coeff k else 0 := by
    intro k
    rw [← mulVec_mulVec, companion_pow_mulVec_zero hm g k k.isLt]
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp_rw [hterm]
  simp

lemma modByMonic_coeff_eq_aeval_companion {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 0 < m)
    {g : R[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) (h : R[X]) (k : Fin m) :
    (h %ₘ g).coeff k = (aeval (companion m g) h) k ⟨0, hm⟩ := by
  have hdiv := (modByMonic_add_div h g).symm
  have h0 : (aeval (companion m g) h) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) =
      (aeval (companion m g) (h %ₘ g)) *ᵥ Pi.single ⟨0, hm⟩ (1 : R) := by
    conv_lhs => rw [hdiv]
    rw [map_add, map_mul, add_mulVec]
    have hcomm : aeval (companion m g) g * aeval (companion m g) (h /ₘ g) =
        aeval (companion m g) (h /ₘ g) * aeval (companion m g) g := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [hcomm, ← mulVec_mulVec,
      aeval_companion_self_mulVec_zero hm hg_monic hg_deg, mulVec_zero, add_zero]
  have hdeg : (h %ₘ g).natDegree < m := by
    by_cases hrem : h %ₘ g = 0
    · rw [hrem, natDegree_zero]; exact hm
    · have hlt : (h %ₘ g).degree < g.degree := degree_modByMonic_lt h hg_monic
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_monic.ne_zero])
  rw [aeval_companion_of_natDegree_lt hm g hdeg] at h0
  have hk := congr_fun h0 k
  simp only [mulVec, dotProduct, Pi.single_apply] at hk
  rw [Finset.sum_eq_single ⟨0, hm⟩] at hk
  · simpa using hk.symm
  · intro j _ hj; simp [hj]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma vandermonde_mul_companion {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) :
    vandermonde c * companion m g = diagonal c * vandermonde c := by
  ext i j
  rw [mul_apply, diagonal_mul, vandermonde_apply]
  by_cases hj : (j : ℕ) + 1 = m
  · have hsum : (∑ k : Fin m, vandermonde c i k * companion m g k j) =
        -∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp [vandermonde_apply, companion, hj, mul_comm]
    rw [hsum]
    have heval : g.eval (c i) = c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ) := by
      rw [eval_eq_sum_range, hg_deg, Finset.sum_range_succ, ← hg_deg, hg_monic.coeff_natDegree,
        one_mul, add_comm, hg_deg, Fin.sum_univ_eq_sum_range (fun k => g.coeff k * c i ^ k)]
    rw [hroot i] at heval
    have hpowm : -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) = c i ^ m := by
      calc -(∑ k : Fin m, g.coeff k * c i ^ (k : ℕ))
          = c i ^ m - (c i ^ m + ∑ k : Fin m, g.coeff k * c i ^ (k : ℕ)) := by ring
        _ = c i ^ m - 0 := by rw [← heval]
        _ = c i ^ m := sub_zero _
    rw [hpowm, show c i ^ m = c i ^ ((j : ℕ) + 1) by rw [hj], pow_succ']
  · have hlt : (j : ℕ) + 1 < m := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hlt⟩]
    · simp [vandermonde_apply, companion, hj, pow_succ']
    · intro k _ hk
      have hne : (k : ℕ) ≠ (j : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp [companion, hj, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma vandermonde_mul_aeval_companion {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (p : R[X]) :
    vandermonde c * aeval (companion m g) p = diagonal (fun i => p.eval (c i)) * vandermonde c := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, eval_add]
    rw [ih₁, ih₂, ← diagonal_add, add_mul]
  | monomial k a =>
    simp only [aeval_monomial, eval_monomial]
    have hpow : ∀ k : ℕ, vandermonde c * companion m g ^ k =
        diagonal (fun i => c i ^ k) * vandermonde c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc,
          vandermonde_mul_companion c g hg_monic hg_deg hroot,
          ← mul_assoc, diagonal_mul_diagonal]
        simp_rw [← pow_succ]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, hpow k]
    ext i j
    simp [diagonal_mul, mul_assoc]

lemma charpoly_aeval_companion_of_isUnit_vandermonde {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin m → R) (g : R[X]) (hg_monic : g.Monic) (hg_deg : g.natDegree = m)
    (hroot : ∀ i : Fin m, g.eval (c i) = 0) (hV : IsUnit (vandermonde c).det) (p : R[X]) :
    (aeval (companion m g) p).charpoly = ∏ i : Fin m, (X - C (p.eval (c i))) := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det (vandermonde c)).mpr hV
  have hUinv : (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.inv_mul
  have hUinv' : (↑U : Matrix (Fin m) (Fin m) R) * (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) = 1 := by
    exact_mod_cast U.mul_inv
  have hconj : aeval (companion m g) p =
      (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
    have h1 := vandermonde_mul_aeval_companion c g hg_monic hg_deg hroot p
    rw [← hU] at h1
    calc aeval (companion m g) p
        = 1 * aeval (companion m g) p := (one_mul _).symm
      _ = ((↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (↑U : Matrix (Fin m) (Fin m) R)) * aeval (companion m g) p := by
            rw [hUinv]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * ((↑U : Matrix (Fin m) (Fin m) R) * aeval (companion m g) p) := by
            rw [mul_assoc]
      _ = (↑(U⁻¹) : Matrix (Fin m) (Fin m) R) * (diagonal (fun i => p.eval (c i)) * (↑U : Matrix (Fin m) (Fin m) R)) := by
            rw [h1]
  rw [hconj, Matrix.charpoly_mul_comm, mul_assoc, hUinv', mul_one, Matrix.charpoly_diagonal]

end PolyAndCompanion

section CriticalPolyAndDualIdentity

noncomputable def critPolyOfPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (aeval (companion (n - 1) (monicDeriv n p)) p).charpoly

noncomputable def critPoly {n : ℕ} (a : Fin (n - 1) → ℂ) : ℂ[X] :=
  critPolyOfPoly n (polyOf a)

noncomputable def remCoeffs {n : ℕ} (a : Fin (n - 1) → ℂ) : Fin (n - 1) → ℂ :=
  fun k => ((polyOf a) ^ 2 % derivative (polyOf a)).coeff k

lemma remCoeffs_eq_aeval_companion {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : Fin (n - 1)) :
    remCoeffs a k =
      (aeval (companion (n - 1) (monicDeriv n (polyOf a))) ((polyOf a) ^ 2)) k ⟨0, by omega⟩ := by
  unfold remCoeffs
  rw [Polynomial.mod_def]
  rw [← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn a) (natDegree_polyOf hn a)]
  exact modByMonic_coeff_eq_aeval_companion (by omega)
    (monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    (natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    ((polyOf a) ^ 2) k

lemma contDiff_coeff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p q : E → ℂ[X]} (hp : ∀ k, ContDiff ℂ 2 (fun x => (p x).coeff k))
    (hq : ∀ k, ContDiff ℂ 2 (fun x => (q x).coeff k)) (k : ℕ) :
    ContDiff ℂ 2 (fun x => (p x * q x).coeff k) := by
  simp_rw [coeff_mul]
  exact ContDiff.sum fun ij _ => (hp ij.1).mul (hq ij.2)

lemma contDiff_coeff_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {p : ι → E → ℂ[X]}
    (hp : ∀ i ∈ s, ∀ k, ContDiff ℂ 2 (fun x => (p i x).coeff k)) :
    ∀ k, ContDiff ℂ 2 (fun x => (∏ i ∈ s, p i x).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    exact contDiff_const
  | insert a s ha ih =>
    intro k
    have heq : (fun x => (∏ i ∈ insert a s, p i x).coeff k) =
        fun x => (p a x * ∏ i ∈ s, p i x).coeff k := by
      ext x; rw [Finset.prod_insert ha]
    rw [heq]
    exact contDiff_coeff_mul (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma contDiff_charpoly_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ i j, ContDiff ℂ 2 (fun x => M x i j)) (k : ℕ) :
    ContDiff ℂ 2 (fun x => (M x).charpoly.coeff k) := by
  have heq : (fun x => (M x).charpoly.coeff k) =
      fun x => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M x)) (σ i) i).coeff k := by
    ext x
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_coeff_prod Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (X - C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    exact contDiff_const.sub (by split_ifs <;> [exact hM (σ i) i; exact contDiff_const])
  · have hcm : (fun x => (charmatrix (M x) (σ i) i).coeff r) =
        fun x => (-C (M x (σ i) i)).coeff r := by
      ext x; simp [charmatrix, h]
    rw [hcm]
    simp_rw [coeff_neg, coeff_C]
    have hdiff : ContDiff ℂ 2 (fun x => if r = 0 then M x (σ i) i else 0) := by
      split_ifs
      · exact hM (σ i) i
      · exact contDiff_const
    exact hdiff.neg

lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A B : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℂ 2 (fun x => B x i j)) :
    ∀ i j, ContDiff ℂ 2 (fun x => (A x * B x) i j) := by
  intro i j
  have heq : (fun x => (A x * B x) i j) = fun x => ∑ k : Fin m, A x i k * B x k j := by
    ext x; rw [Matrix.mul_apply]
  rw [heq]
  exact ContDiff.sum fun k _ => (hA i k).mul (hB k j)

lemma contDiff_matrix_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j)) :
    ∀ (d : ℕ) (i j : Fin m), ContDiff ℂ 2 (fun x => (A x ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact contDiff_const
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact contDiff_matrix_mul ih hA i j

lemma contDiff_aeval_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m N : ℕ} {A : E → Matrix (Fin m) (Fin m) ℂ} {p : E → ℂ[X]}
    (hA : ∀ i j, ContDiff ℂ 2 (fun x => A x i j))
    (hp : ∀ k, ContDiff ℂ 2 (fun x => (p x).coeff k))
    (hdeg : ∀ x, (p x).natDegree ≤ N) :
    ∀ i j, ContDiff ℂ 2 (fun x => (aeval (A x) (p x)) i j) := by
  intro i j
  have heq : (fun x => (aeval (A x) (p x)) i j) =
      fun x => ∑ k ∈ Finset.range (N + 1), (p x).coeff k * (A x ^ k) i j := by
    ext x
    have hpeq : p x = ∑ k ∈ Finset.range (N + 1), C ((p x).coeff k) * X ^ k := by
      apply Polynomial.ext
      intro r
      rw [finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg x) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h1 := congr_arg (fun q => (aeval (A x) q) i j) hpeq
    rw [h1]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun k _ => (hp k).mul (contDiff_matrix_pow hA k i j)

lemma contDiff_companion_monicDeriv_polyOf {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n - 1)) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ =>
      companion (n - 1) (monicDeriv n (polyOf a)) i j) := by
  simp only [companion, of_apply]
  split_ifs
  · simp_rw [coeff_monicDeriv, coeff_polyOf hn]
    have hcoeff : ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ =>
        if (i : ℕ) + 1 = n then (1 : ℂ)
        else if h : (i : ℕ) + 1 < n - 1 then a ⟨(i : ℕ) + 1, h⟩
        else 0) := by
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    exact (contDiff_const.mul (hcoeff.mul contDiff_const)).neg
  · exact contDiff_const
  · exact contDiff_const

lemma contDiff_polyOf_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (polyOf a).coeff k) := by
  simp_rw [coeff_polyOf hn]
  split_ifs
  · exact contDiff_const
  · exact contDiff_apply ℂ ℂ _
  · exact contDiff_const

lemma contDiff_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) := by
  apply contDiff_charpoly_coeff
  exact contDiff_aeval_entry
    (contDiff_companion_monicDeriv_polyOf hn)
    (contDiff_polyOf_coeff hn)
    (fun a => le_of_eq (natDegree_polyOf hn a))

lemma differentiable_critPoly_coeff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => (critPoly a).coeff k) :=
  (contDiff_critPoly_coeff hn k).differentiable (by simp)

lemma contDiff_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => remCoeffs a) := by
  rw [contDiff_pi]
  intro k
  simp_rw [remCoeffs_eq_aeval_companion hn, sq]
  exact contDiff_aeval_entry
    (contDiff_companion_monicDeriv_polyOf hn)
    (fun r => contDiff_coeff_mul (contDiff_polyOf_coeff hn) (contDiff_polyOf_coeff hn) r)
    (fun a => by
      have := natDegree_mul_le (p := polyOf a) (q := polyOf a)
      exact le_trans this (by rw [natDegree_polyOf hn a]))
    k ⟨0, by omega⟩

lemma differentiable_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    Differentiable ℂ (fun a : Fin (n - 1) → ℂ => remCoeffs a) :=
  (contDiff_remCoeffs hn).differentiable (by simp)

lemma contDiff1_remCoeffs {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 1 (fun a : Fin (n - 1) → ℂ => remCoeffs a) :=
  (contDiff_remCoeffs hn).of_le (by norm_num)

def IsDualLift (f : ℝ → ℂ) (d : DualNumber ℂ) : Prop :=
  f 0 = d.fst ∧ HasDerivAt f d.snd 0

lemma isDualLift_const (c : ℂ) : IsDualLift (fun _ => c) (inl c) :=
  ⟨rfl, hasDerivAt_const 0 c⟩

lemma isDualLift_affine (x v : ℂ) :
    IsDualLift (fun t : ℝ => x + (t : ℂ) * v) (inl x + inr v) := by
  constructor
  · simp
  · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) (1 * v) 0 := h1.mul_const v
    simpa [one_mul] using h2.const_add x

lemma isDualLift_add {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t + g t) (d₁ + d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.add hg.2⟩

lemma isDualLift_neg {f : ℝ → ℂ} {d : DualNumber ℂ}
    (hf : IsDualLift f d) : IsDualLift (fun t => -f t) (-d) :=
  ⟨by simp [hf.1], hf.2.neg⟩

lemma isDualLift_sub {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t - g t) (d₁ - d₂) :=
  ⟨by simp [hf.1, hg.1], hf.2.sub hg.2⟩

lemma isDualLift_mul {f g : ℝ → ℂ} {d₁ d₂ : DualNumber ℂ}
    (hf : IsDualLift f d₁) (hg : IsDualLift g d₂) :
    IsDualLift (fun t => f t * g t) (d₁ * d₂) := by
  constructor
  · simp [hf.1, hg.1]
  · have h : HasDerivAt (fun t => f t * g t) (d₁.snd * g 0 + f 0 * d₂.snd) 0 := hf.2.mul hg.2
    rw [hf.1, hg.1] at h
    refine h.congr_deriv ?_
    rw [DualNumber.snd_mul]
    ring

lemma isDualLift_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {d : ι → DualNumber ℂ}
    (h : ∀ i ∈ s, IsDualLift (f i) (d i)) :
    IsDualLift (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDualLift_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact isDualLift_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isDualLift_poly_mul {p q : ℝ → ℂ[X]} {pd qd : (DualNumber ℂ)[X]}
    (hp : ∀ k, IsDualLift (fun t => (p t).coeff k) (pd.coeff k))
    (hq : ∀ k, IsDualLift (fun t => (q t).coeff k) (qd.coeff k)) (k : ℕ) :
    IsDualLift (fun t => (p t * q t).coeff k) ((pd * qd).coeff k) := by
  simp_rw [coeff_mul]
  exact isDualLift_sum _ fun ij _ => isDualLift_mul (hp ij.1) (hq ij.2)

lemma isDualLift_poly_prod {ι : Type*} (s : Finset ι) {p : ι → ℝ → ℂ[X]}
    {pd : ι → (DualNumber ℂ)[X]}
    (hp : ∀ i ∈ s, ∀ k, IsDualLift (fun t => (p i t).coeff k) ((pd i).coeff k)) :
    ∀ k, IsDualLift (fun t => (∏ i ∈ s, p i t).coeff k) ((∏ i ∈ s, pd i).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
  | insert a s ha ih =>
    intro k
    simp_rw [Finset.prod_insert ha]
    exact isDualLift_poly_mul (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi)) k

lemma isDualLift_charpoly {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Md : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hM : ∀ i j, IsDualLift (fun t => M t i j) (Md i j)) (k : ℕ) :
    IsDualLift (fun t => (M t).charpoly.coeff k) ((Md.charpoly).coeff k) := by
  have hL : (fun t => (M t).charpoly.coeff k) =
      fun t => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix (M t)) (σ i) i).coeff k := by
    ext t
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _; rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
  have hR : (Md.charpoly).coeff k =
      ∑ σ : Equiv.Perm (Fin m),
        inl ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin m, (charmatrix Md) (σ i) i).coeff k := by
    rw [Matrix.charpoly, Matrix.det_apply, finsetSum_coeff]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, coeff_smul, zsmul_eq_mul]
    have hcast : ((Equiv.Perm.sign σ : ℤ) : DualNumber ℂ) = inl ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [← map_intCast (inlHom ℂ ℂ)]; rfl
    rw [hcast]
  rw [hL, hR]
  refine isDualLift_sum Finset.univ fun σ _ => isDualLift_mul (isDualLift_const _) ?_
  refine isDualLift_poly_prod Finset.univ (fun i _ r => ?_) k
  by_cases h : σ i = i
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (X - C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (X - C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_sub, coeff_X, coeff_C]
    refine isDualLift_sub ?_ ?_
    · split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
    · split_ifs <;> [exact hM (σ i) i; exact isDualLift_const 0]
  · have hcm1 : (fun t => (charmatrix (M t) (σ i) i).coeff r) =
        fun t => (-C (M t (σ i) i)).coeff r := by ext t; simp [charmatrix, h]
    have hcm2 : (charmatrix Md (σ i) i).coeff r = (-C (Md (σ i) i)).coeff r := by
      simp [charmatrix, h]
    rw [hcm1, hcm2]
    simp_rw [coeff_neg, coeff_C]
    exact isDualLift_neg (by split_ifs <;> [exact hM (σ i) i; exact isDualLift_const 0])

lemma isDualLift_matrix_mul {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad Bd : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j))
    (hB : ∀ i j, IsDualLift (fun t => B t i j) (Bd i j)) :
    ∀ i j, IsDualLift (fun t => (A t * B t) i j) ((Ad * Bd) i j) := by
  intro i j
  simp_rw [Matrix.mul_apply]
  exact isDualLift_sum Finset.univ fun k _ => isDualLift_mul (hA i k) (hB k j)

lemma isDualLift_matrix_pow {m : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j)) :
    ∀ (d : ℕ) (i j : Fin m), IsDualLift (fun t => (A t ^ d) i j) ((Ad ^ d) i j) := by
  intro d
  induction d with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> [exact isDualLift_const 1; exact isDualLift_const 0]
  | succ d ih =>
    intro i j
    simp_rw [pow_succ]
    exact isDualLift_matrix_mul ih hA i j

lemma isDualLift_aeval {m N : ℕ} {A : ℝ → Matrix (Fin m) (Fin m) ℂ}
    {Ad : Matrix (Fin m) (Fin m) (DualNumber ℂ)}
    {p : ℝ → ℂ[X]} {pd : (DualNumber ℂ)[X]}
    (hA : ∀ i j, IsDualLift (fun t => A t i j) (Ad i j))
    (hp : ∀ k, IsDualLift (fun t => (p t).coeff k) (pd.coeff k))
    (hdeg : ∀ t, (p t).natDegree ≤ N) (hdegd : pd.natDegree ≤ N) :
    ∀ i j, IsDualLift (fun t => (aeval (A t) (p t)) i j) ((aeval Ad pd) i j) := by
  intro i j
  have hpeq : ∀ t, (aeval (A t) (p t)) i j =
      ∑ k ∈ Finset.range (N + 1), (p t).coeff k * (A t ^ k) i j := by
    intro t
    have h1 : p t = ∑ k ∈ Finset.range (N + 1), C ((p t).coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg t) (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval (A t) q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  have hdeq : (aeval Ad pd) i j =
      ∑ k ∈ Finset.range (N + 1), pd.coeff k * (Ad ^ k) i j := by
    have h1 : pd = ∑ k ∈ Finset.range (N + 1), C (pd.coeff k) * X ^ k := by
      apply Polynomial.ext; intro r
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r < N + 1
      · rw [Finset.sum_eq_single r]; · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_range.mpr hr) h
      · rw [Finset.sum_eq_zero]
        · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegd (by omega))
        · intro b hb; simp [show r ≠ b by have := Finset.mem_range.mp hb; omega]
    have h2 := congr_arg (fun q => (aeval Ad q) i j) h1
    rw [h2]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Matrix.sum_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hpeq, hdeq]
  exact isDualLift_sum (Finset.range (N + 1)) fun k _ =>
    isDualLift_mul (hp k) (isDualLift_matrix_pow hA k i j)

lemma eval_map_inl_add_inr (q : ℂ[X]) (x y : ℂ) :
    (q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inl (q.eval x) + inr (y * q.derivative.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, eval_add, derivative_add, ih₁, ih₂]
    ext <;> simp [mul_add]
  | monomial k a =>
    simp only [Polynomial.map_monomial, eval_monomial, derivative_monomial, inlHom_apply]
    have hpow : ∀ k : ℕ, (inl x + inr y : DualNumber ℂ) ^ k =
        inl (x ^ k) + inr ((k : ℂ) * x ^ (k - 1) * y) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        ext
        · simp [pow_succ]
        · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero,
            snd_add, snd_inl, snd_inr, zero_add]
          cases k with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
            ring
    rw [hpow k]
    ext
    · simp
    · simp only [DualNumber.snd_mul, fst_inl, snd_inl, fst_add, fst_inr, add_zero,
        snd_add, snd_inr, zero_add, zero_mul]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring

lemma eval_eps_mul_map_inl (q : ℂ[X]) (x y : ℂ) :
    (C (eps : DualNumber ℂ) * q.map (inlHom ℂ ℂ)).eval (inl x + inr y) =
      inr (q.eval x) := by
  rw [eval_mul, eval_C, eval_map_inl_add_inr]
  ext
  · simp
  · simp

lemma exists_perturbation_injective {m : ℕ} (c : Fin m → ℂ) :
    ∃ N : ℕ, ∀ k ≥ N,
      Function.Injective (fun i : Fin m =>
        c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)) := by
  let bad : Set ℕ := {k : ℕ | ∃ i j : Fin m, i ≠ j ∧
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
    c j + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((j : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)}
  have hfin : bad.Finite := by
    have hsub : bad ⊆ ⋃ p ∈ (Finset.univ.offDiag : Finset (Fin m × Fin m)),
        {k : ℕ | c p.1 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.1 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2) =
                c p.2 + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((p.2 : ℂ) - ((m - 1 : ℕ) : ℂ) / 2)} := by
      intro k hk
      rcases hk with ⟨i, j, hij, heq⟩
      exact Set.mem_biUnion (x := (i, j))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩) heq
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => ?_
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hdiff_ne : ((p.1 : ℂ) - (p.2 : ℂ)) ≠ 0 := by
      intro h
      have h1 : (p.1 : ℂ) = (p.2 : ℂ) := sub_eq_zero.mp h
      exact hij (Fin.ext (Nat.cast_injective h1))
    refine Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂ => ?_
    dsimp only [Set.mem_ofPred_eq] at hk₁ hk₂
    have h1 : (((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) - ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
        ((p.1 : ℂ) - (p.2 : ℂ)) = 0 := by
      linear_combination hk₁ - hk₂
    have h2 : ((1 / ((k₁ + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((1 / ((k₂ + 1 : ℕ) : ℝ) : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdiff_ne)
    have h3 : (1 : ℝ) / ((k₁ + 1 : ℕ) : ℝ) = 1 / ((k₂ + 1 : ℕ) : ℝ) := Complex.ofReal_injective h2
    have h4 : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) := by
      have := congr_arg Inv.inv h3
      simpa using this
    exact Nat.succ_injective (Nat.cast_injective h4)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk i j hij => ?_⟩
  by_contra hne
  have hmem : k ∈ bad := ⟨i, j, hne, hij⟩
  have hle := hN hmem
  omega

lemma list_prod_eq_fin_prod {R : Type*} [CommMonoid R] (L : List R) :
    L.prod = ∏ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ (fun i : Fin (L.length + 1) => (a :: L)[i])

lemma exists_roots_prod_of_monic {m : ℕ} {g : ℂ[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = m) :
    ∃ c : Fin m → ℂ, g = ∏ i : Fin m, (X - C (c i)) := by
  have hsp : g.Splits := IsAlgClosed.splits g
  have hcard : g.roots.card = m := by rw [← hg_deg]; exact hsp.natDegree_eq_card_roots.symm
  let L := g.roots.toList
  have hlen : L.length = m := by rw [Multiset.length_toList, hcard]
  refine ⟨fun i => L[i.cast hlen.symm], ?_⟩
  have hprod := hsp.eq_prod_roots_of_monic hg_monic
  conv_lhs => rw [hprod]
  have hml : g.roots = Multiset.ofList L := (Multiset.coe_toList g.roots).symm
  conv_lhs => rw [hml]
  rw [Multiset.map_coe, Multiset.prod_coe, list_prod_eq_fin_prod]
  refine Finset.prod_equiv (finCongr (by simp [hlen])) (by simp) fun i _ => ?_
  simp

lemma critPolyOfPoly_eq_prod {n : ℕ} (_hn : 2 ≤ n) {p : ℂ[X]}
    (_hm : p.Monic) (_hd : p.natDegree = n)
    {c : Fin (n - 1) → ℂ} (hg : monicDeriv n p = ∏ i : Fin (n - 1), (X - C (c i))) :
    critPolyOfPoly n p = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) := by
  obtain ⟨N, hN⟩ := exists_perturbation_injective c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun k i =>
    c i + ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun k => ∏ i : Fin (n - 1), (X - C (cseq k i))
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun k : ℕ => cseq k i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun k : ℕ => ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have heq_ev : ∀ k ≥ N,
      (aeval (companion (n - 1) (gseq k)) p).charpoly =
        ∏ i : Fin (n - 1), (X - C (p.eval (cseq k i))) := by
    intro k hk
    have hmon : (gseq k).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hdeg : (gseq k).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    have hroot : ∀ i : Fin (n - 1), (gseq k).eval (cseq k i) = 0 := by
      intro i
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hV : IsUnit (vandermonde (cseq k)).det :=
      isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr (hN k hk))
    exact charpoly_aeval_companion_of_isUnit_vandermonde (cseq k) (gseq k) hmon hdeg hroot hV p
  apply Polynomial.ext
  intro r
  have hLHS : Filter.Tendsto (fun k => ((aeval (companion (n - 1) (gseq k)) p).charpoly).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        ((aeval (companion (n - 1) (∏ i : Fin (n - 1), (X - C (v i)))) p).charpoly).coeff r) := by
      refine (contDiff_charpoly_coeff (m := n - 1) ?_ r).continuous
      refine contDiff_aeval_entry ?_ (fun _ => contDiff_const) (fun _ => le_rfl)
      intro i j
      simp only [companion, of_apply]
      split_ifs
      · refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) i).neg
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      · exact contDiff_const
      · exact contDiff_const
    have htc : Filter.Tendsto cseq Filter.atTop (nhds c) := tendsto_pi_nhds.mpr htend_c
    have hlim := (hcont.tendsto c).comp htc
    have hval : ((aeval (companion (n - 1) (∏ i : Fin (n - 1), (X - C (c i)))) p).charpoly).coeff r =
        (critPolyOfPoly n p).coeff r := by
      unfold critPolyOfPoly
      rw [← hg]
    rwa [hval] at hlim
  have hRHS : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff r)) := by
    have hp_cd_all : ∀ q : ℂ[X], ContDiff ℂ 2 (fun z : ℂ => q.eval z) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp_rw [eval_add]; exact ih₁.add ih₂
      | monomial k a => simp_rw [eval_monomial]; exact contDiff_const.mul (contDiff_id.pow k)
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ =>
        (∏ i : Fin (n - 1), (X - C (p.eval (v i)))).coeff r) := by
      refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      refine contDiff_const.sub ?_
      split_ifs
      · exact (hp_cd_all p).comp (contDiff_apply ℂ ℂ l)
      · exact contDiff_const
    exact (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
  have hLHS' : Filter.Tendsto (fun k => (∏ i : Fin (n - 1), (X - C (p.eval (cseq k i)))).coeff r)
      Filter.atTop (nhds ((critPolyOfPoly n p).coeff r)) := by
    refine hLHS.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    rw [heq_ev k hk]
  exact tendsto_nhds_unique hLHS' hRHS

noncomputable def critRHS (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  -(X ^ 2 * derivative P) + (C (m : ℂ) * X - C (P.coeff (m - 1))) * P

lemma prod_X_sub_C_coeff_sub_one {ι : Type*} (s : Finset ι) (v : ι → ℂ) (hs : 1 ≤ s.card) :
    (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) = -∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    simp only [Nat.add_sub_cancel]
    by_cases hs0 : s = ∅
    · subst hs0
      simp
    · have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      have hmon : (∏ i ∈ s, (X - C (v i))).Monic :=
        monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
      have hdeg : (∏ i ∈ s, (X - C (v i))).natDegree = s.card := by
        rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
        simp
      rw [sub_mul, coeff_sub, coeff_C_mul]
      have hX : (X * ∏ i ∈ s, (X - C (v i))).coeff s.card =
          (∏ i ∈ s, (X - C (v i))).coeff (s.card - 1) := by
        conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
        rw [coeff_X_mul]
      have hc1 : (∏ i ∈ s, (X - C (v i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.coeff_natDegree
      rw [hX, ih hs1, hc1, mul_one]
      ring

lemma prod_dual_sq_eq {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ∏ i ∈ s, (X - C (inl (v i) + inr ((v i) ^ 2))) =
      (∏ i ∈ s, (X - C (v i))).map (inlHom ℂ ℂ) +
      C (eps : DualNumber ℂ) *
        (-(X ^ 2 * derivative (∏ i ∈ s, (X - C (v i)))) +
          (C (s.card : ℂ) * X + C (∑ i ∈ s, v i)) * (∏ i ∈ s, (X - C (v i)))).map
            (inlHom ℂ ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha, ih]
    set P : ℂ[X] := ∏ i ∈ s, (X - C (v i))
    set S : ℂ := ∑ i ∈ s, v i
    set R : ℂ[X] := -(X ^ 2 * derivative P) + (C (s.card : ℂ) * X + C S) * P
    have hlin : X - C (inl (v a) + inr ((v a) ^ 2)) =
        (X - C (v a)).map (inlHom ℂ ℂ) -
          C (eps : DualNumber ℂ) * (C ((v a) ^ 2)).map (inlHom ℂ ℂ) := by
      simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, inlHom_apply, C_add, ← C_mul]
      have hinr : inr ((v a) ^ 2) = (eps : DualNumber ℂ) * inl ((v a) ^ 2) := by
        ext <;> simp
      rw [hinr]
      ring
    have heps2 : (C (eps : DualNumber ℂ)) * C (eps : DualNumber ℂ) = 0 := by
      rw [← C_mul]
      have : (eps : DualNumber ℂ) * eps = 0 := by ext <;> simp
      rw [this, map_zero]
    rw [hlin]
    set A : (DualNumber ℂ)[X] := (X - C (v a)).map (inlHom ℂ ℂ)
    set B : (DualNumber ℂ)[X] := (C ((v a) ^ 2)).map (inlHom ℂ ℂ)
    set E : (DualNumber ℂ)[X] := C (eps : DualNumber ℂ)
    set P' : (DualNumber ℂ)[X] := P.map (inlHom ℂ ℂ)
    set R' : (DualNumber ℂ)[X] := R.map (inlHom ℂ ℂ)
    have hexpand : (A - E * B) * (P' + E * R') =
        ((X - C (v a)) * P).map (inlHom ℂ ℂ) +
          E * ((X - C (v a)) * R - C ((v a) ^ 2) * P).map (inlHom ℂ ℂ) := by
      have h1 : (A - E * B) * (P' + E * R') = A * P' + E * (A * R' - B * P') - (E * E) * (B * R') := by
        rw [sub_mul, mul_add, mul_add, mul_sub]
        have h2 : E * B * (E * R') = (E * E) * (B * R') := by
          rw [mul_assoc, mul_left_comm B E, ← mul_assoc]
        have h3 : A * (E * R') = E * (A * R') := by rw [← mul_assoc, mul_comm A E, mul_assoc]
        have h4 : E * B * P' = E * (B * P') := by rw [mul_assoc]
        rw [h2, h3, h4]
        abel
      rw [h1, heps2, zero_mul, sub_zero]
      simp only [A, B, P', R', Polynomial.map_mul, Polynomial.map_sub]
    rw [hexpand]
    congr 2
    apply congr_arg (Polynomial.map (inlHom ℂ ℂ))
    have hderiv : derivative ((X - C (v a)) * P) = P + (X - C (v a)) * derivative P := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    simp only [R, Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring

lemma dual_critPoly_eq_of_distinct_crit {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ)
    {c : Fin (n - 1) → ℂ} (hc_inj : Function.Injective c)
    (hg : monicDeriv n (polyOf a) = ∏ i : Fin (n - 1), (X - C (c i))) :
    let p := polyOf a
    let R := p ^ 2 % derivative p
    let pd : (DualNumber ℂ)[X] := p.map (inlHom ℂ ℂ) + C eps * R.map (inlHom ℂ ℂ)
    let gd : (DualNumber ℂ)[X] :=
      (monicDeriv n p).map (inlHom ℂ ℂ) + C eps * (monicDeriv n R).map (inlHom ℂ ℂ)
    ∀ k : ℕ, (((aeval (companion (n - 1) gd) pd).charpoly).coeff k).snd =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  intro p R pd gd k
  set g := monicDeriv n p
  have hg_mon : g.Monic := monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a)
  have hg_deg : g.natDegree = n - 1 := natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a)
  have hR_eq : R = p ^ 2 %ₘ g := by
    dsimp only [R, g, p]
    rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn a) (natDegree_polyOf hn a)]
  have hR_deg : R.natDegree < n - 1 := by
    rw [hR_eq]
    by_cases hrem : p ^ 2 %ₘ g = 0
    · rw [hrem, natDegree_zero]; omega
    · have hlt : (p ^ 2 %ₘ g).degree < g.degree := degree_modByMonic_lt (p ^ 2) hg_mon
      rw [← hg_deg]
      exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hg_mon.ne_zero])
  have hgd_deg_R : (monicDeriv n R).natDegree < n - 1 := by
    have h1 : (monicDeriv n R).natDegree ≤ (derivative R).natDegree := by
      rw [monicDeriv]; exact natDegree_C_mul_le _ _
    have h2 : (derivative R).natDegree ≤ R.natDegree - 1 := natDegree_derivative_le R
    omega
  have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
  have hgd_mon : gd.Monic := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    exact (hg_mon.map (inlHom ℂ ℂ)).add_of_left (degree_lt_degree hlt)
  have hgd_deg : gd.natDegree = n - 1 := by
    have hgm : (g.map (inlHom ℂ ℂ)).natDegree = n - 1 := by
      rw [natDegree_map_eq_of_injective hinj _, hg_deg]
    have hlt : (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree <
        (g.map (inlHom ℂ ℂ)).natDegree := by
      rw [hgm]
      calc (C (eps : DualNumber ℂ) * (monicDeriv n R).map (inlHom ℂ ℂ)).natDegree
          ≤ ((monicDeriv n R).map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ = (monicDeriv n R).natDegree := natDegree_map_eq_of_injective hinj _
        _ < n - 1 := hgd_deg_R
    dsimp only [gd]
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hgm]
  have hg_root : ∀ i : Fin (n - 1), g.eval (c i) = 0 := by
    intro i; rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hg_deriv_ne : ∀ i : Fin (n - 1), g.derivative.eval (c i) ≠ 0 := by
    intro i
    rw [show g = ∏ j : Fin (n - 1), (X - C (c j)) from hg, derivative_prod_finset, eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun h => hji (hc_inj h.symm))
    · intro j _ hji
      rw [eval_mul, eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have hz : ∏ l ∈ Finset.univ.erase j, (X - C (c l)).eval (c i) = 0 :=
        Finset.prod_eq_zero hi_mem (by simp)
      rw [hz, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  let δ : Fin (n - 1) → ℂ := fun i => -((monicDeriv n R).eval (c i) / g.derivative.eval (c i))
  let cd : Fin (n - 1) → DualNumber ℂ := fun i => inl (c i) + inr (δ i)
  have hgd_root : ∀ i : Fin (n - 1), gd.eval (cd i) = 0 := by
    intro i
    dsimp only [gd, cd]
    rw [eval_add, eval_map_inl_add_inr, eval_eps_mul_map_inl, hg_root i]
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, δ, snd_zero]
      rw [neg_mul, div_mul_cancel₀ _ (hg_deriv_ne i), neg_add_cancel]
  have hV_unit : IsUnit (vandermonde cd).det := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have hfst : fst (vandermonde cd).det = (vandermonde c).det := by
      have hmap : (vandermonde cd).map (TrivSqZeroExt.fstHom ℂ ℂ ℂ) = vandermonde c := by
        ext i j
        simp only [Matrix.map_apply, vandermonde_apply, map_pow, fstHom_apply, cd,
          fst_add, fst_inl, fst_inr, add_zero]
      rw [← hmap]
      exact AlgHom.map_det (TrivSqZeroExt.fstHom ℂ ℂ ℂ) (vandermonde cd)
    rw [hfst]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hc_inj)
  have hchar := charpoly_aeval_companion_of_isUnit_vandermonde cd gd hgd_mon hgd_deg hgd_root hV_unit pd
  have hp_eval : ∀ i : Fin (n - 1), pd.eval (cd i) = inl (p.eval (c i)) + inr ((p.eval (c i)) ^ 2) := by
    intro i
    dsimp only [pd, cd]
    rw [eval_add, eval_map_inl_add_inr, eval_eps_mul_map_inl]
    have hp'_zero : p.derivative.eval (c i) = 0 := by
      have h1 := hg_root i
      dsimp only [g, monicDeriv] at h1
      rw [eval_mul, eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hR_eval : R.eval (c i) = (p.eval (c i)) ^ 2 := by
      have hdiv := modByMonic_add_div (p ^ 2) g
      have he := congr_arg (eval (c i)) hdiv
      rw [eval_add, eval_mul, hg_root i, zero_mul, add_zero, eval_pow] at he
      rw [hR_eq, he]
    rw [hp'_zero, mul_zero, hR_eval]
    ext <;> simp
  simp_rw [hp_eval] at hchar
  rw [hchar, prod_dual_sq_eq]
  have hcp : critPoly a = ∏ i : Fin (n - 1), (X - C (p.eval (c i))) :=
    critPolyOfPoly_eq_prod hn (monic_polyOf hn a) (natDegree_polyOf hn a) hg
  rw [hcp]
  have hcoeff_m1 : (∏ i : Fin (n - 1), (X - C (p.eval (c i)))).coeff (n - 1 - 1) =
      -∑ i : Fin (n - 1), p.eval (c i) := by
    have := prod_X_sub_C_coeff_sub_one Finset.univ (fun i : Fin (n - 1) => p.eval (c i)) (by simp; omega)
    simpa using this
  rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
  simp only [inlHom_apply, snd_add, snd_inl, zero_add, DualNumber.snd_mul, fst_eps, snd_eps,
    zero_mul, one_mul, fst_inl, Finset.card_univ, Fintype.card_fin]
  simp only [critRHS, hcoeff_m1, map_neg, sub_neg_eq_add]

lemma fderiv_critPoly_remCoeffs {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) (k : ℕ) :
    fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) a (remCoeffs a) =
      (critRHS (n - 1) (critPoly a)).coeff k := by
  obtain ⟨c, hc⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
    (natDegree_monicDeriv hn (monic_polyOf hn a) (natDegree_polyOf hn a))
  obtain ⟨N, hN⟩ := exists_perturbation_injective c
  let cseq : ℕ → Fin (n - 1) → ℂ := fun j i =>
    c i + ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2)
  let gseq : ℕ → ℂ[X] := fun j => ∏ i : Fin (n - 1), (X - C (cseq j i))
  let aseq : ℕ → Fin (n - 1) → ℂ := fun j r =>
    if (r : ℕ) = 0 then a ⟨0, by omega⟩
    else (n : ℂ) / ((r : ℕ) : ℂ) * (gseq j).coeff ((r : ℕ) - 1)
  have hsum_zero : ∑ i : Fin (n - 1), ((i : ℂ) - ((n - 1 - 1 : ℕ) : ℂ) / 2) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_nat : (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) / 2 := by
      have h := Finset.sum_range_id (n - 1)
      have h2 : 2 * (∑ i ∈ Finset.range (n - 1), i) = (n - 1) * (n - 1 - 1) := by
        rw [h, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd]
      have h3 : (2 : ℂ) * (∑ i : Fin (n - 1), (i : ℂ)) = ((n - 1 : ℕ) : ℂ) * ((n - 1 - 1 : ℕ) : ℂ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ))]
        have h2c : ((2 * ∑ i ∈ Finset.range (n - 1), i : ℕ) : ℂ) = (((n - 1) * (n - 1 - 1) : ℕ) : ℂ) :=
          congr_arg Nat.cast h2
        push_cast at h2c
        exact h2c
      linear_combination h3 / 2
    rw [hsum_nat]
    ring
  have hsum_c : ∑ i : Fin (n - 1), c i = 0 := by
    have h1 := prod_X_sub_C_coeff_sub_one Finset.univ c (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [← hc, coeff_monicDeriv, Nat.sub_add_cancel (by omega : 1 ≤ n - 1)] at h1
    have h2 : (polyOf a).coeff (n - 1) = 0 := coeff_sub_one_polyOf hn a
    rw [h2, zero_mul, mul_zero] at h1
    exact neg_eq_zero.mp h1.symm
  have hgseq_m1 : ∀ j, (gseq j).coeff (n - 1 - 1) = 0 := by
    intro j
    have h1 := prod_X_sub_C_coeff_sub_one Finset.univ (cseq j) (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    have hsum : ∑ i : Fin (n - 1), cseq j i = 0 := by
      simp only [cseq, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_c, hsum_zero, mul_zero, add_zero]
    rw [hsum, neg_zero]
  have hmd_aseq : ∀ j, monicDeriv n (polyOf (aseq j)) = gseq j := by
    intro j
    have hg_mon : (gseq j).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hg_deg : (gseq j).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp
    apply Polynomial.ext
    intro r
    rw [coeff_monicDeriv, coeff_polyOf hn]
    by_cases hr : r + 1 = n
    · have hrm : r = n - 1 := by omega
      subst hrm
      have h1 : (n - 1 + 1 : ℕ) = n := by omega
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [h1, ite_true, one_mul, inv_mul_cancel₀ hn0]
      rw [← hg_deg, hg_mon.coeff_natDegree]
    · by_cases hr1 : r + 1 < n - 1
      · simp only [hr, hr1, dite_true, ite_false, aseq]
        have hne0 : r + 1 ≠ 0 := Nat.succ_ne_zero r
        simp only [hne0, ite_false, Nat.add_sub_cancel]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne0
        field_simp
      · by_cases hrm1 : r = n - 1 - 1
        · subst hrm1
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (hgseq_m1 j).symm
        · have hgt : (gseq j).natDegree < r := by omega
          simp only [hr, hr1, dite_false, ite_false, zero_mul, mul_zero]
          exact (coeff_eq_zero_of_natDegree_lt hgt).symm
  have htend_c : ∀ i : Fin (n - 1), Filter.Tendsto (fun j : ℕ => cseq j i) Filter.atTop (nhds (c i)) := by
    intro i
    have h0 : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have h1 : Filter.Tendsto (fun j : ℕ => ((1 / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp h0
      simpa [Function.comp_def] using h
    simpa [cseq] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  have htend_g : ∀ r : ℕ, Filter.Tendsto (fun j : ℕ => (gseq j).coeff r) Filter.atTop
      (nhds ((monicDeriv n (polyOf a)).coeff r)) := by
    intro r
    have hcont : Continuous (fun v : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (v i))).coeff r) := by
      refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
      simp_rw [coeff_sub, coeff_X, coeff_C]
      exact contDiff_const.sub
        (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
    have hlim := (hcont.tendsto c).comp (tendsto_pi_nhds.mpr htend_c)
    rwa [← hc] at hlim
  have htend_a : Filter.Tendsto aseq Filter.atTop (nhds a) := by
    rw [tendsto_pi_nhds]
    intro r
    by_cases hr0 : (r : ℕ) = 0
    · have hr' : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hr']
      simp only [aseq, ite_true]
      exact tendsto_const_nhds
    · simp only [aseq, hr0, ite_false]
      have hlim := (tendsto_const_nhds (x := (n : ℂ) / ((r : ℕ) : ℂ))).mul (htend_g ((r : ℕ) - 1))
      have hval : (n : ℂ) / ((r : ℕ) : ℂ) * (monicDeriv n (polyOf a)).coeff ((r : ℕ) - 1) = a r := by
        rw [coeff_monicDeriv, Nat.sub_add_cancel (by omega : 1 ≤ (r : ℕ)), coeff_polyOf hn]
        have h1 : (r : ℕ) ≠ n := by omega
        simp only [h1, ite_false, r.isLt, dite_true, Fin.eta]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0' : ((r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        field_simp
      rwa [hval] at hlim
  have hLHS_eq : ∀ b : Fin (n - 1) → ℂ,
      let pb := polyOf b
      let Rb := pb ^ 2 % derivative pb
      let pbd : (DualNumber ℂ)[X] := pb.map (inlHom ℂ ℂ) + C eps * Rb.map (inlHom ℂ ℂ)
      let gbd : (DualNumber ℂ)[X] :=
        (monicDeriv n pb).map (inlHom ℂ ℂ) + C eps * (monicDeriv n Rb).map (inlHom ℂ ℂ)
      (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd =
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b) := by
    intro b pb Rb pbd gbd
    have hinj : Function.Injective (inlHom ℂ ℂ) := TrivSqZeroExt.inl_injective
    have hR_deg : Rb.natDegree < n - 1 := by
      have hR_eq : Rb = pb ^ 2 %ₘ monicDeriv n pb := by
        dsimp only [Rb, pb]
        rw [Polynomial.mod_def, ← monicDeriv_eq_mul_inv_leadingCoeff hn (monic_polyOf hn b) (natDegree_polyOf hn b)]
      rw [hR_eq]
      by_cases hrem : pb ^ 2 %ₘ monicDeriv n pb = 0
      · rw [hrem, natDegree_zero]; omega
      · have hmon := monic_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b)
        have hdeg := natDegree_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b)
        have hlt : (pb ^ 2 %ₘ monicDeriv n pb).degree < (monicDeriv n pb).degree :=
          degree_modByMonic_lt (pb ^ 2) hmon
        rw [← hdeg]
        exact (natDegree_lt_iff_degree_lt hrem).mpr (by rwa [← degree_eq_natDegree hmon.ne_zero])
    have hRb_eq : ∀ r : ℕ, Rb.coeff r = if h : r < n - 1 then remCoeffs b ⟨r, h⟩ else 0 := by
      intro r
      split_ifs with h
      · rfl
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hlift_p : ∀ r : ℕ,
        IsDualLift (fun t : ℝ => (polyOf (b + (t : ℂ) • remCoeffs b)).coeff r) (pbd.coeff r) := by
      intro r
      dsimp only [pbd, pb]
      rw [coeff_add, coeff_map, coeff_C_mul, coeff_map, inlHom_apply, hRb_eq, coeff_polyOf hn]
      simp_rw [coeff_polyOf hn]
      by_cases h1 : r = n
      · have h2' : ¬ n < n - 1 := by omega
        simp only [h1, ite_true, h2', dite_false, map_zero, mul_zero, add_zero]
        exact isDualLift_const 1
      · by_cases h2 : r < n - 1
        · simp only [h1, ite_false, h2, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            inlHom_apply]
          have heq : inl (b ⟨r, h2⟩) + eps * inl (remCoeffs b ⟨r, h2⟩) =
              inl (b ⟨r, h2⟩) + inr (remCoeffs b ⟨r, h2⟩) := by
            ext <;> simp
          rw [heq]
          exact isDualLift_affine (b ⟨r, h2⟩) (remCoeffs b ⟨r, h2⟩)
        · simp only [h1, ite_false, h2, dite_false, map_zero, mul_zero, add_zero]
          exact isDualLift_const 0
    have hlift_comp : ∀ i j : Fin (n - 1),
        IsDualLift (fun t : ℝ => companion (n - 1) (monicDeriv n (polyOf (b + (t : ℂ) • remCoeffs b))) i j)
          (companion (n - 1) gbd i j) := by
      intro i j
      simp only [companion, of_apply]
      split_ifs
      · refine isDualLift_neg ?_
        dsimp only [gbd, pb]
        rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
        simp_rw [coeff_monicDeriv]
        have hmul := isDualLift_mul (isDualLift_const (n : ℂ)⁻¹)
          (isDualLift_mul (hlift_p ((i : ℕ) + 1)) (isDualLift_const (((i : ℕ) + 1 : ℕ) : ℂ)))
        have heq : inl (n : ℂ)⁻¹ * (pbd.coeff ((i : ℕ) + 1) * inl (((i : ℕ) + 1 : ℕ) : ℂ)) =
            inlHom ℂ ℂ ((n : ℂ)⁻¹ * ((polyOf b).coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) +
            eps * inlHom ℂ ℂ ((n : ℂ)⁻¹ * (Rb.coeff ((i : ℕ) + 1) * (((i : ℕ) + 1 : ℕ) : ℂ))) := by
          dsimp only [pbd, pb]
          rw [coeff_add, coeff_map, coeff_C_mul, coeff_map]
          ext <;> simp [inlHom_apply]
        rwa [heq] at hmul
      · exact isDualLift_const 1
      · exact isDualLift_const 0
    have hpbd_deg : pbd.natDegree ≤ n := by
      calc pbd.natDegree
          ≤ max (pb.map (inlHom ℂ ℂ)).natDegree
              (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_add_le _ _
        _ ≤ n := by
            apply max_le
            · rw [natDegree_map_eq_of_injective hinj _, natDegree_polyOf hn b]
            · calc (C (eps : DualNumber ℂ) * Rb.map (inlHom ℂ ℂ)).natDegree
                  ≤ (Rb.map (inlHom ℂ ℂ)).natDegree := natDegree_C_mul_le _ _
                _ = Rb.natDegree := natDegree_map_eq_of_injective hinj _
                _ ≤ n := by omega
    have hlift_cp := isDualLift_charpoly
      (isDualLift_aeval hlift_comp hlift_p (fun t => le_of_eq (natDegree_polyOf hn _)) hpbd_deg) k
    have hderiv_line : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (((aeval (companion (n - 1) gbd) pbd).charpoly).coeff k).snd 0 := hlift_cp.2
    have hfderiv : HasDerivAt (fun t : ℝ => (critPoly (b + (t : ℂ) • remCoeffs b)).coeff k)
        (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) 0 := by
      have hfd := ((differentiable_critPoly_coeff hn k b).hasFDerivAt).restrictScalars ℝ
      have hline : HasDerivAt (fun t : ℝ => b + (t : ℂ) • remCoeffs b) (remCoeffs b) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • remCoeffs b) ((1 : ℂ) • remCoeffs b) 0 :=
          h1.smul_const (remCoeffs b)
        simpa [one_smul] using h2.const_add b
      have hb0 : b + ((0 : ℝ) : ℂ) • remCoeffs b = b := by simp
      rw [← hb0] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [hb0] at hcomp
      exact hcomp
    exact hderiv_line.unique hfderiv
  have hcont_LHS : Continuous (fun b : Fin (n - 1) → ℂ =>
      fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b (remCoeffs b)) := by
    have hdiff_cp : ContDiff ℂ 1 (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) :=
      (contDiff_critPoly_coeff hn k).of_le (by norm_num)
    have hcont_fd : Continuous (fun b : Fin (n - 1) → ℂ =>
        fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) b) :=
      hdiff_cp.continuous_fderiv (by simp)
    exact Continuous.clm_apply hcont_fd (differentiable_remCoeffs hn).continuous
  have hcont_RHS : Continuous (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) := by
    have h1 : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (critPoly b).coeff r) :=
      fun r => (differentiable_critPoly_coeff hn r).continuous
    have hRHS_eq : (fun b : Fin (n - 1) → ℂ => (critRHS (n - 1) (critPoly b)).coeff k) =
        fun b =>
          -((X ^ 2 * derivative (critPoly b)).coeff k) +
          ((C ((n - 1 : ℕ) : ℂ) * X - C ((critPoly b).coeff (n - 1 - 1))) * critPoly b).coeff k := by
      ext b; simp [critRHS]
    rw [hRHS_eq]
    have hder : ∀ r, Continuous (fun b : Fin (n - 1) → ℂ => (derivative (critPoly b)).coeff r) := by
      intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul continuous_const
    have hmul : ∀ {p q : (Fin (n - 1) → ℂ) → ℂ[X]},
        (∀ r, Continuous (fun b => (p b).coeff r)) →
        (∀ r, Continuous (fun b => (q b).coeff r)) →
        ∀ r, Continuous (fun b => (p b * q b).coeff r) := by
      intro p q hp hq r
      simp_rw [coeff_mul]
      exact continuous_finsetSum _ fun ij _ => (hp ij.1).mul (hq ij.2)
    refine (hmul (fun _ => continuous_const) hder k).neg.add (hmul (fun r => ?_) h1 k)
    simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    exact continuous_const.sub (by split_ifs <;> [exact h1 (n - 1 - 1); exact continuous_const])
  have hLimL := (hcont_LHS.tendsto a).comp htend_a
  have hLimR := (hcont_RHS.tendsto a).comp htend_a
  have hLimL' : Filter.Tendsto (fun j => (critRHS (n - 1) (critPoly (aseq j))).coeff k)
      Filter.atTop (nhds (fderiv ℂ (fun x => (critPoly x).coeff k) a (remCoeffs a))) := by
    refine hLimL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with j hj
    dsimp only [Function.comp_def]
    rw [← hLHS_eq (aseq j)]
    exact dual_critPoly_eq_of_distinct_crit hn (aseq j) (hN j hj) (hmd_aseq j) k
  exact tendsto_nhds_unique hLimL' hLimR

end CriticalPolyAndDualIdentity

lemma rootMultiplicity_derivative_of_pos {p : ℂ[X]} (hp : p ≠ 0) {ξ : ℂ}
    (hpos : 1 ≤ p.rootMultiplicity ξ) :
    p.derivative.rootMultiplicity ξ = p.rootMultiplicity ξ - 1 := by
  set k := p.rootMultiplicity ξ
  obtain ⟨q, hq_eq, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp ξ
  have hq_eval : q.eval ξ ≠ 0 := by
    intro h
    exact hq_ndvd (dvd_iff_isRoot.mpr h)
  have hp' : p.derivative = (X - C ξ) ^ (k - 1) * (C (k : ℂ) * q + (X - C ξ) * q.derivative) := by
    rw [hq_eq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]
    have hpow : (X - C ξ) ^ k = (X - C ξ) ^ (k - 1) * (X - C ξ) := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    conv_lhs => rw [hpow]
    ring
  have hfac_eval : (C (k : ℂ) * q + (X - C ξ) * q.derivative).eval ξ ≠ 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq_eval
  have hfac_ne : C (k : ℂ) * q + (X - C ξ) * q.derivative ≠ 0 := by
    intro h; rw [h, eval_zero] at hfac_eval; exact hfac_eval rfl
  rw [hp', rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero ξ)) hfac_ne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hfac_eval), add_zero]

lemma centered_monic_eq_X_pow_of_critVal_zero {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hm : p.Monic) (hd : p.natDegree = n) (hc : p.coeff (n - 1) = 0)
    (hcv : ∀ c : ℂ, p.derivative.IsRoot c → p.eval c = 0) :
    p = X ^ n := by
  have hp_ne : p ≠ 0 := hm.ne_zero
  have hp'_deg : p.derivative.natDegree = n - 1 := natDegree_derivative_of_monic hn hm hd
  have hp'_ne : p.derivative ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hp'_deg; omega
  have hsp : p.Splits := IsAlgClosed.splits p
  have hsp' : p.derivative.Splits := IsAlgClosed.splits p.derivative
  let S : Finset ℂ := p.roots.toFinset
  have hsum_p : ∑ ξ ∈ S, p.rootMultiplicity ξ = n := by
    have h1 : ∑ ξ ∈ S, Multiset.count ξ p.roots = p.roots.card :=
      Multiset.toFinset_sum_count_eq p.roots
    simp_rw [count_roots] at h1
    rw [h1, ← hd]
    exact hsp.natDegree_eq_card_roots.symm
  have hsub : p.derivative.roots.toFinset ⊆ S := by
    intro c hc'
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hc'
    rw [Multiset.mem_toFinset, mem_roots hp_ne]
    exact hcv c hc'
  have hsum_p' : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = n - 1 := by
    have h1 : ∑ ξ ∈ p.derivative.roots.toFinset, p.derivative.rootMultiplicity ξ = n - 1 := by
      have h0 : ∑ ξ ∈ p.derivative.roots.toFinset, Multiset.count ξ p.derivative.roots =
          p.derivative.roots.card := Multiset.toFinset_sum_count_eq p.derivative.roots
      simp_rw [count_roots] at h0
      rw [h0, ← hp'_deg]
      exact hsp'.natDegree_eq_card_roots.symm
    rw [← h1]
    apply (Finset.sum_subset hsub _).symm
    intro ξ _ hnot
    rw [Multiset.mem_toFinset, mem_roots hp'_ne] at hnot
    exact rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)
  have hpos_S : ∀ ξ ∈ S, 1 ≤ p.rootMultiplicity ξ := by
    intro ξ hξ
    rw [Multiset.mem_toFinset, mem_roots hp_ne] at hξ
    exact Nat.pos_of_ne_zero (fun h => hp_ne (rootMultiplicity_eq_zero_iff.mp h hξ))
  have hsum_sub : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ + S.card = ∑ ξ ∈ S, p.rootMultiplicity ξ := by
    have hcongr : ∑ ξ ∈ S, p.derivative.rootMultiplicity ξ = ∑ ξ ∈ S, (p.rootMultiplicity ξ - 1) :=
      Finset.sum_congr rfl fun ξ hξ => rootMultiplicity_derivative_of_pos hp_ne (hpos_S ξ hξ)
    rw [hcongr]
    have hadd : ∑ ξ ∈ S, ((p.rootMultiplicity ξ - 1) + 1) = ∑ ξ ∈ S, p.rootMultiplicity ξ :=
      Finset.sum_congr rfl fun ξ hξ => Nat.sub_add_cancel (hpos_S ξ hξ)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hadd
    exact hadd
  rw [hsum_p', hsum_p] at hsum_sub
  have hScard : S.card = 1 := by omega
  obtain ⟨ξ, hS⟩ := Finset.card_eq_one.mp hScard
  have hmult : p.rootMultiplicity ξ = n := by
    rw [hS, Finset.sum_singleton] at hsum_p
    exact hsum_p
  have hroots : p.roots = Multiset.replicate n ξ := by
    ext z
    rw [count_roots, Multiset.count_replicate]
    by_cases hz : z = ξ
    · subst hz; simp [hmult]
    · have hnot : z ∉ S := by rw [hS, Finset.mem_singleton]; exact hz
      rw [Multiset.mem_toFinset, mem_roots hp_ne] at hnot
      simp [Ne.symm hz, rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnot)]
  have hpeq : p = (X - C ξ) ^ n := by
    rw [hsp.eq_prod_roots_of_monic hm, hroots, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff : ((X - C ξ) ^ n).coeff (n - 1) = -(n : ℂ) * ξ := by
    have h1 := prod_X_sub_C_coeff_sub_one (Finset.univ : Finset (Fin n)) (fun _ => ξ) (by simp; omega)
    simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [h1]
    ring
  rw [hpeq, hcoeff] at hc
  have hξ0 : ξ = 0 := by
    have hne : -(n : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact (mul_eq_zero.mp hc).resolve_left hne
  rw [hpeq, hξ0, map_zero, sub_zero]

lemma exists_coeff_bound_of_critVal_bound {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) → ‖a‖ ≤ R := by
  by_contra hcontra
  push Not at hcontra
  have hseq : ∀ k : ℕ, ∃ a : Fin (n - 1) → ℂ,
      (∀ c : ℂ, (polyOf a).derivative.IsRoot c → ‖(polyOf a).eval c‖ ≤ M) ∧
      ((k + 1 : ℕ) : ℝ) ^ n < ‖a‖ := by
    intro k
    exact hcontra (((k + 1 : ℕ) : ℝ) ^ n) (by positivity)
  choose aseq ha_cv ha_norm using hseq
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Kseq : ℕ → ℝ := fun k =>
    Finset.univ.sup' hne (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
  have hK_gt : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < Kseq k := by
    intro k
    have hex : ∃ j : Fin (n - 1), ((k + 1 : ℕ) : ℝ) ^ n < ‖aseq k j‖ := by
      by_contra hall
      push Not at hall
      have hle : ‖aseq k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr hall
      linarith [ha_norm k]
    obtain ⟨j, hj⟩ := hex
    have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
      Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
        (Finset.mem_univ j)
    have hpos_k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) ≤ ((k + 1 : ℕ) : ℝ) ^ n :=
      pow_le_pow_right₀ hpos_k (Nat.sub_le n j)
    have hlt_j : ((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ)) < ‖aseq k j‖ := lt_of_le_of_lt hpow_le hj
    have hexp_pos : (0 : ℝ) < 1 / ((n - (j : ℕ) : ℕ) : ℝ) := by
      have : 0 < n - (j : ℕ) := by omega
      positivity
    have hpow_lt : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) <
        ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hlt_j hexp_pos
    have hsimp : (((k + 1 : ℕ) : ℝ) ^ (n - (j : ℕ))) ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) =
        ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hne0, Real.rpow_one]
    rw [hsimp] at hpow_lt
    exact lt_of_lt_of_le hpow_lt hj_le
  have hK_pos : ∀ k : ℕ, 0 < Kseq k := fun k => lt_trans (by positivity) (hK_gt k)
  let bseq : ℕ → Fin (n - 1) → ℂ := fun k j =>
    (((Kseq k ^ (n - (j : ℕ)))⁻¹ : ℝ) : ℂ) * aseq k j
  have hb_sphere : ∀ k : ℕ, bseq k ∈ Metric.sphere (0 : Fin (n - 1) → ℂ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
      have hj_le : ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)) ≤ Kseq k :=
        Finset.le_sup' (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
          (Finset.mem_univ j)
      have hpow : ‖aseq k j‖ ≤ Kseq k ^ (n - (j : ℕ)) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj_le
          (Nat.cast_nonneg (n - (j : ℕ)))
        rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
        have hne0 : ((n - (j : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
      rw [inv_mul_le_iff₀ (pow_pos (hK_pos k) _), mul_one]
      exact hpow
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hne
        (fun j : Fin (n - 1) => ‖aseq k j‖ ^ (1 / ((n - (j : ℕ) : ℕ) : ℝ)))
      have hnorm_j0 : ‖bseq k j₀‖ = 1 := by
        simp only [bseq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (pow_pos (hK_pos k) _))]
        have hpow : ‖aseq k j₀‖ = Kseq k ^ (n - (j₀ : ℕ)) := by
          have h1 : (‖aseq k j₀‖ ^ (1 / ((n - (j₀ : ℕ) : ℕ) : ℝ))) ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) =
              Kseq k ^ ((n - (j₀ : ℕ) : ℕ) : ℝ) := by rw [← hj₀]
          rw [← Real.rpow_mul (norm_nonneg _), Real.rpow_natCast] at h1
          have hne0 : ((n - (j₀ : ℕ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rwa [one_div_mul_cancel hne0, Real.rpow_one] at h1
        rw [hpow, inv_mul_cancel₀ (ne_of_gt (pow_pos (hK_pos k) _))]
      rw [← hnorm_j0]
      exact norm_le_pi_norm (bseq k) j₀
  obtain ⟨b, hb_mem, φ, hφ_mono, hφ_tend⟩ := (isCompact_sphere (0 : Fin (n - 1) → ℂ) 1).tendsto_subseq hb_sphere
  have hb_cv : ∀ k : ℕ, ∀ c : ℂ, (polyOf (bseq k)).derivative.IsRoot c →
      ‖(polyOf (bseq k)).eval c‖ ≤ (Kseq k ^ n)⁻¹ * M := by
    intro k c hc
    have hscale_eval : ∀ z : ℂ, (polyOf (bseq k)).eval z =
        ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * z) := by
      intro z
      simp only [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
        mul_pow, mul_add, Finset.mul_sum]
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      congr 1
      · field_simp
      · apply Finset.sum_congr rfl
        intro j _
        simp only [bseq, Complex.ofReal_inv, Complex.ofReal_pow]
        have hsub : n = (n - (j : ℕ)) + (j : ℕ) := by omega
        calc ((Kseq k : ℂ) ^ (n - (j : ℕ)))⁻¹ * aseq k j * z ^ (j : ℕ)
            = ((Kseq k : ℂ) ^ (n - (j : ℕ)) * (Kseq k : ℂ) ^ (j : ℕ))⁻¹ *
                (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by field_simp
          _ = ((Kseq k : ℂ) ^ n)⁻¹ * (aseq k j * ((Kseq k : ℂ) ^ (j : ℕ) * z ^ (j : ℕ))) := by
                rw [← pow_add, ← hsub]
    have hscale_deriv : ∀ z : ℂ, (polyOf (bseq k)).derivative.eval z =
        ((Kseq k : ℂ) ^ (n - 1))⁻¹ * (polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) := by
      intro z
      have hK0 : (Kseq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))
      have hd1 : HasDerivAt (fun w : ℂ => (polyOf (bseq k)).eval w) ((polyOf (bseq k)).derivative.eval z) z :=
        Polynomial.hasDerivAt (polyOf (bseq k)) z
      have hd2 : HasDerivAt (fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w))
          (((Kseq k : ℂ) ^ n)⁻¹ * ((polyOf (aseq k)).derivative.eval ((Kseq k : ℂ) * z) * (Kseq k : ℂ))) z := by
        have hlin : HasDerivAt (fun w : ℂ => (Kseq k : ℂ) * w) ((Kseq k : ℂ) * 1) z :=
          (hasDerivAt_id z).const_mul (Kseq k : ℂ)
        rw [mul_one] at hlin
        exact ((Polynomial.hasDerivAt (polyOf (aseq k)) ((Kseq k : ℂ) * z)).comp z hlin).const_mul _
      have heq_f : (fun w : ℂ => (polyOf (bseq k)).eval w) =
          fun w : ℂ => ((Kseq k : ℂ) ^ n)⁻¹ * (polyOf (aseq k)).eval ((Kseq k : ℂ) * w) :=
        funext hscale_eval
      rw [heq_f] at hd1
      have huniq := hd1.unique hd2
      rw [huniq]
      have hpow : (Kseq k : ℂ) ^ n = (Kseq k : ℂ) ^ (n - 1) * (Kseq k : ℂ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hpow]
      field_simp
    have hc_a : (polyOf (aseq k)).derivative.IsRoot ((Kseq k : ℂ) * c) := by
      rw [IsRoot] at hc ⊢
      rw [hscale_deriv c] at hc
      have hne0 : ((Kseq k : ℂ) ^ (n - 1))⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hK_pos k))))
      exact (mul_eq_zero.mp hc).resolve_left hne0
    rw [hscale_eval c, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (hK_pos k))]
    exact mul_le_mul_of_nonneg_left (ha_cv k _ hc_a) (inv_nonneg.mpr (pow_nonneg (le_of_lt (hK_pos k)) _))
  have hcrit_eq : critPoly b = X ^ (n - 1) := by
    apply Polynomial.ext
    intro r
    have hlim1 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((critPoly b).coeff r)) :=
      ((differentiable_critPoly_coeff hn r).continuous.tendsto b).comp hφ_tend
    have hlim2 : Filter.Tendsto (fun k => (critPoly (bseq (φ k))).coeff r) Filter.atTop
        (nhds ((X ^ (n - 1) : ℂ[X]).coeff r)) := by
      have hfactor : ∀ k : ℕ, ∃ v : Fin (n - 1) → ℂ,
          critPoly (bseq (φ k)) = ∏ i : Fin (n - 1), (X - C (v i)) ∧
          ∀ i, ‖v i‖ ≤ (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M := by
        intro k
        obtain ⟨c, hc⟩ := exists_roots_prod_of_monic
          (monic_monicDeriv hn (monic_polyOf hn (bseq (φ k))) (natDegree_polyOf hn (bseq (φ k))))
          (natDegree_monicDeriv hn (monic_polyOf hn (bseq (φ k))) (natDegree_polyOf hn (bseq (φ k))))
        refine ⟨fun i => (polyOf (bseq (φ k))).eval (c i),
          critPolyOfPoly_eq_prod hn (monic_polyOf hn _) (natDegree_polyOf hn _) hc, fun i => ?_⟩
        have hroot : (polyOf (bseq (φ k))).derivative.IsRoot (c i) := by
          have h1 : (monicDeriv n (polyOf (bseq (φ k)))).eval (c i) = 0 := by
            rw [hc, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
          rw [monicDeriv, eval_mul, eval_C] at h1
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        refine le_trans (hb_cv (φ k) (c i) hroot) ?_
        apply mul_le_mul_of_nonneg_right _ hM
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (le_of_lt (hK_gt (φ k))) n)
      choose v hv_eq hv_bound using hfactor
      have hv_tend : Filter.Tendsto v Filter.atTop (nhds 0) := by
        rw [tendsto_pi_nhds]
        intro i
        change Filter.Tendsto (fun k => v k i) Filter.atTop (nhds 0)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun k => norm_nonneg _) (fun k => hv_bound k i) ?_
        have h0 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ) ^ n)⁻¹ * M) Filter.atTop (nhds (0 * M)) := by
          refine Filter.Tendsto.mul_const M ?_
          have h1 : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
            have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa [one_div, Nat.cast_add, Nat.cast_one] using h
          have h2 : Filter.Tendsto (fun k : ℕ => (((φ k + 1 : ℕ) : ℝ)⁻¹) ^ n) Filter.atTop (nhds (0 ^ n)) :=
            (h1.comp hφ_mono.tendsto_atTop).pow n
          rw [zero_pow (by omega : n ≠ 0)] at h2
          simpa [inv_pow] using h2
        simpa using h0
      have hcont : Continuous (fun w : Fin (n - 1) → ℂ => (∏ i : Fin (n - 1), (X - C (w i))).coeff r) := by
        refine (contDiff_coeff_prod Finset.univ (fun l _ s => ?_) r).continuous
        simp_rw [coeff_sub, coeff_X, coeff_C]
        exact contDiff_const.sub
          (by split_ifs <;> [exact contDiff_apply ℂ ℂ l; exact contDiff_const])
      have hlim := (hcont.tendsto 0).comp hv_tend
      have hzero : (∏ i : Fin (n - 1), (X - C ((0 : Fin (n - 1) → ℂ) i))) = X ^ (n - 1) := by
        simp
      rw [hzero] at hlim
      simpa [Function.comp_def, hv_eq] using hlim
    exact tendsto_nhds_unique hlim1 hlim2
  have hb_cv0 : ∀ c : ℂ, (polyOf b).derivative.IsRoot c → (polyOf b).eval c = 0 := by
    intro c hc
    obtain ⟨cs, hcs⟩ := exists_roots_prod_of_monic
      (monic_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b))
      (natDegree_monicDeriv hn (monic_polyOf hn b) (natDegree_polyOf hn b))
    have hc_mem : ∃ i : Fin (n - 1), c = cs i := by
      have h1 : (monicDeriv n (polyOf b)).eval c = 0 := by
        rw [monicDeriv, eval_mul, eval_C, hc, mul_zero]
      rw [hcs, eval_prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hc_mem
    have hprod := critPolyOfPoly_eq_prod hn (monic_polyOf hn b) (natDegree_polyOf hn b) hcs
    have hev : (critPoly b).eval ((polyOf b).eval (cs i)) = 0 := by
      change (critPolyOfPoly n (polyOf b)).eval _ = 0
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hcrit_eq, eval_pow, eval_X] at hev
    exact eq_zero_of_pow_eq_zero hev
  have hb_Xn : polyOf b = X ^ n :=
    centered_monic_eq_X_pow_of_critVal_zero hn (monic_polyOf hn b) (natDegree_polyOf hn b)
      (coeff_sub_one_polyOf hn b) hb_cv0
  have hb_zero : b = 0 := by
    rw [← coeffsOf_polyOf hn b, hb_Xn]
    ext j
    simp only [coeffsOf, coeff_X_pow, Pi.zero_apply]
    have hne : (j : ℕ) ≠ n := by omega
    simp [hne]
  rw [mem_sphere_zero_iff_norm, hb_zero, norm_zero] at hb_mem
  norm_num at hb_mem

noncomputable def monicPoly (m : ℕ) (y : Fin m → ℂ) : ℂ[X] :=
  X ^ m + ∑ k : Fin m, C (y k) * X ^ (k : ℕ)

lemma coeff_monicPoly (m : ℕ) (y : Fin m → ℂ) (k : ℕ) :
    (monicPoly m y).coeff k =
      if k = m then 1
      else if h : k < m then y ⟨k, h⟩
      else 0 := by
  unfold monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : k = m
  · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
    rw [if_pos hkm, hsum, add_zero, if_pos hkm]
  · by_cases hk : k < m
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = y ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx; simp [show k ≠ (x : ℕ) by intro h; exact hx (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_pos hk]
    · have hsum : (∑ x : Fin m, if k = (x : ℕ) then y x else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _; simp [show k ≠ (x : ℕ) by omega]
      rw [if_neg hkm, zero_add, hsum, if_neg hkm, dif_neg hk]

lemma monicPoly_of_monic {m : ℕ} {P : ℂ[X]} (hm : P.Monic) (hd : P.natDegree = m) :
    monicPoly m (fun k : Fin m => P.coeff k) = P := by
  apply Polynomial.ext
  intro k
  rw [coeff_monicPoly]
  by_cases hkm : k = m
  · subst hkm; simp [← hd, hm.coeff_natDegree]
  · by_cases hk : k < m
    · simp [hkm, hk]
    · have hgt : P.natDegree < k := by omega
      simp [hkm, hk, coeff_eq_zero_of_natDegree_lt hgt]

lemma lipschitzOnWith_closedBall_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} (hf : ContDiff ℂ 1 f) (x₀ : E) (R : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K f (closedBall x₀ R) := by
  have hcd : ContDiff ℝ 1 f := hf.restrict_scalars ℝ
  have hcont : ContinuousOn (fun x => ‖fderiv ℝ f x‖) (closedBall x₀ R) :=
    (hcd.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hcd.differentiable (by simp) x) (fun x hx => ?_)⟩
  have h1 : ‖fderiv ℝ f x‖ ≤ C := by
    have := hC x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
  exact NNReal.coe_le_coe.mp (le_trans h1 (le_max_left _ _))

lemma hasDerivAt_prod_X_sub_C_of_sq {ι : Type*} (s_set : Finset ι)
    {w : ι → ℝ → ℂ} {c : ℂ} {s : ℝ}
    (hw : ∀ j ∈ s_set, HasDerivAt (w j) (c * (w j s) ^ 2) s) :
    ∀ k : ℕ, HasDerivAt (fun t => (∏ j ∈ s_set, (X - C (w j t))).coeff k)
      (c * (-(X ^ 2 * derivative (∏ j ∈ s_set, (X - C (w j s)))) +
        (C (s_set.card : ℂ) * X + C (∑ j ∈ s_set, w j s)) * (∏ j ∈ s_set, (X - C (w j s)))).coeff k) s := by
  classical
  induction s_set using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, map_zero, zero_mul,
      Finset.sum_empty, add_zero, derivative_one, mul_zero, neg_zero, coeff_zero, coeff_one]
    exact hasDerivAt_const s _
  | insert a t ha ih =>
    intro k
    have hwa := hw a (Finset.mem_insert_self a t)
    have hwt := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    have hmul_eq : (fun u => (∏ j ∈ insert a t, (X - C (w j u))).coeff k) =
        fun u => ((X - C (w a u)) * ∏ j ∈ t, (X - C (w j u))).coeff k := by
      ext u; rw [Finset.prod_insert ha]
    rw [hmul_eq]
    set P : ℝ → ℂ[X] := fun u => ∏ j ∈ t, (X - C (w j u))
    set S : ℂ := ∑ j ∈ t, w j s
    set R : ℂ[X] := -(X ^ 2 * derivative (P s)) + (C (t.card : ℂ) * X + C S) * P s
    have hlin_deriv : ∀ r : ℕ, HasDerivAt (fun u => (X - C (w a u)).coeff r)
        (c * (-C ((w a s) ^ 2)).coeff r) s := by
      intro r
      simp_rw [coeff_sub, coeff_X, coeff_C, coeff_neg, coeff_C]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [one_ne_zero, ite_false, ite_true, zero_sub]
        have hneg : HasDerivAt (fun u => -w a u) (-(c * w a s ^ 2)) s := hwa.neg
        refine hneg.congr_deriv ?_
        ring
      · simp only [hr0, ite_false, sub_zero, neg_zero, mul_zero]
        exact hasDerivAt_const s _
    have hsum_deriv : HasDerivAt (fun u => ((X - C (w a u)) * P u).coeff k)
        (c * ((X - C (w a s)) * R - C ((w a s) ^ 2) * P s).coeff k) s := by
      simp_rw [coeff_mul]
      refine (HasDerivAt.fun_sum fun ij _ => (hlin_deriv ij.1).mul (hwt ij.2)).congr_deriv ?_
      rw [coeff_sub, coeff_mul, coeff_mul, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ij _
      simp only [coeff_neg]
      ring
    refine hsum_deriv.congr_deriv ?_
    congr 1
    apply congr_arg (fun q : ℂ[X] => q.coeff k)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hderiv : derivative ((X - C (w a s)) * P s) = P s + (X - C (w a s)) * derivative (P s) := by
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hderiv]
    dsimp only [P, R, S]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow]
    ring

section ComplexMobiusGeneral

noncomputable def mobiusValC (β v : ℂ) (s : ℝ) : ℂ :=
  v / (1 - (s : ℂ) * β * v)

lemma mobiusValC_denom_ne_zero {R₀ : ℝ} (hR₀ : R₀ < 1) {β : ℂ} (hβ : ‖β‖ ≤ R₀)
    {v : ℂ} (hv : ‖v‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - (s : ℂ) * β * v ≠ 0 := by
  have hs_n : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hprod : ‖(s : ℂ) * β * v‖ ≤ R₀ := by
    rw [norm_mul, norm_mul]
    have hR₀_nn : 0 ≤ R₀ := (norm_nonneg β).trans hβ
    calc ‖(s : ℂ)‖ * ‖β‖ * ‖v‖ ≤ 1 * R₀ * 1 := by gcongr
      _ = R₀ := by ring
  intro h0
  have h1 : (1 : ℂ) = (s : ℂ) * β * v := sub_eq_zero.mp h0
  have hn : ‖(1 : ℂ)‖ ≤ R₀ := by rw [h1]; exact hprod
  rw [norm_one] at hn
  linarith

lemma norm_mobiusValC_le {R₀ : ℝ} (hR₀ : R₀ < 1) {β : ℂ} (hβ : ‖β‖ ≤ R₀)
    {v : ℂ} (hv : ‖v‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖mobiusValC β v s‖ ≤ (1 - R₀)⁻¹ := by
  have hs_n : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hden_lo : 1 - R₀ ≤ ‖1 - (s : ℂ) * β * v‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) ((s : ℂ) * β * v)
    rw [norm_one] at hsub
    have hprod : ‖(s : ℂ) * β * v‖ ≤ R₀ := by
      rw [norm_mul, norm_mul]
      have hR₀_nn : 0 ≤ R₀ := (norm_nonneg β).trans hβ
      calc ‖(s : ℂ)‖ * ‖β‖ * ‖v‖ ≤ 1 * R₀ * 1 := by gcongr
        _ = R₀ := by ring
    linarith
  have hpos : 0 < 1 - R₀ := by linarith
  dsimp only [mobiusValC]
  rw [norm_div]
  calc ‖v‖ / ‖1 - (s : ℂ) * β * v‖
      ≤ 1 / (1 - R₀) := div_le_div₀ zero_le_one hv hpos hden_lo
    _ = (1 - R₀)⁻¹ := one_div _

lemma hasDerivAt_mobiusValC {R₀ : ℝ} (hR₀ : R₀ < 1) {β : ℂ} (hβ : ‖β‖ ≤ R₀)
    {v : ℂ} (hv : ‖v‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => mobiusValC β v t) (β * (mobiusValC β v s) ^ 2) s := by
  have hden : 1 - (s : ℂ) * β * v ≠ 0 := mobiusValC_denom_ne_zero hR₀ hβ hv hs
  have hlin : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * β * v) (-β * v) s := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h1 := ((ht.mul_const β).mul_const v).const_sub (1 : ℂ)
    exact h1.congr_deriv (by ring)
  have hdiv := (hasDerivAt_const s v).div hlin hden
  exact hdiv.congr_deriv (by
    dsimp only [mobiusValC]
    field_simp [hden]
    ring)

noncomputable def critVFC (m : ℕ) (β : ℂ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k => β * (critRHS m (monicPoly m y)).coeff k

lemma contDiff_critVFC (m : ℕ) (β : ℂ) : ContDiff ℂ 1 (critVFC m β) := by
  have h2 : ContDiff ℂ 2 (critVFC m β) := by
    rw [contDiff_pi]
    intro k
    unfold critVFC
    refine contDiff_const.mul ?_
    have h1 : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (monicPoly m y).coeff r) := by
      intro r
      simp_rw [coeff_monicPoly]
      split_ifs
      · exact contDiff_const
      · exact contDiff_apply ℂ ℂ _
      · exact contDiff_const
    have hder : ∀ r, ContDiff ℂ 2 (fun y : Fin m → ℂ => (derivative (monicPoly m y)).coeff r) := by
      intro r; simp_rw [coeff_derivative]; exact (h1 (r + 1)).mul contDiff_const
    have hRHS_eq : (fun y : Fin m → ℂ => (critRHS m (monicPoly m y)).coeff k) =
        fun y => -((X ^ 2 * derivative (monicPoly m y)).coeff k) +
          ((C (m : ℂ) * X - C ((monicPoly m y).coeff (m - 1))) * monicPoly m y).coeff k := by
      ext y; simp [critRHS]
    rw [hRHS_eq]
    refine (contDiff_coeff_mul (fun _ => contDiff_const) hder k).neg.add
      (contDiff_coeff_mul (fun r => ?_) h1 k)
    simp_rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    exact contDiff_const.sub
      (by split_ifs <;> [exact h1 (m - 1); exact contDiff_const])
  exact h2.of_le (by norm_num)

lemma hasDerivWithinAt_critPoly_of_complex_ode {n : ℕ} (hn : 2 ≤ n) (β : ℂ)
    {γ : ℝ → Fin (n - 1) → ℂ} {S : Set ℝ} {s : ℝ}
    (hγ : HasDerivWithinAt γ (β • remCoeffs (γ s)) S s) (k : ℕ) :
    HasDerivWithinAt (fun t => (critPoly (γ t)).coeff k)
      (β * (critRHS (n - 1) (critPoly (γ s))).coeff k) S s := by
  have hfd := ((differentiable_critPoly_coeff hn k (γ s)).hasFDerivAt).restrictScalars ℝ
  have hcomp := hfd.comp_hasDerivWithinAt s hγ
  have hval : (fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)).restrictScalars ℝ
      (β • remCoeffs (γ s)) =
      β * (critRHS (n - 1) (critPoly (γ s))).coeff k := by
    change fderiv ℂ (fun x : Fin (n - 1) → ℂ => (critPoly x).coeff k) (γ s)
      (β • remCoeffs (γ s)) = _
    rw [map_smul, smul_eq_mul, fderiv_critPoly_remCoeffs hn (γ s) k]
  simpa [Function.comp_def, hval] using hcomp

lemma critPoly_eq_mobius_of_complex_ode {n : ℕ} (hn : 2 ≤ n) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {β : ℂ} (hβ : ‖β‖ ≤ R₀)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_cont : ContinuousOn α (Icc 0 b))
    (hα_ode : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt α (β • remCoeffs (α s)) (Icc 0 b) s)
    {v : Fin (n - 1) → ℂ} (hv : ∀ j : Fin (n - 1), ‖v j‖ ≤ 1)
    (hinit : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) 0))) :
    ∀ s ∈ Icc (0 : ℝ) b, critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (α s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  have hc_mon : ∀ s, (critPoly (α s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (α s)).natDegree = n - 1 := fun s => by
    rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s =>
    monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := fun s => by
    dsimp only [Mpoly]
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp [natDegree_X_sub_C]
  have hc_deriv_icc : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt cvec (critVFC (n - 1) β (cvec s)) (Icc 0 b) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have hk := hasDerivWithinAt_critPoly_of_complex_ode hn β (hα_ode s hs) k
    have hcp : monicPoly (n - 1) (cvec s) = critPoly (α s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    refine hk.congr_deriv ?_
    simp only [critVFC, hcp]
    try rfl
  have hm_deriv : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt mvec (critVFC (n - 1) β (mvec s)) (Icc 0 b) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hb1⟩
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusValC β (v j))
      (c := β) (s := s) (fun j _ => hasDerivAt_mobiusValC hR₀ hβ (hv j) hs01) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusValC β (v j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusValC β (v j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine (h1.hasDerivWithinAt (s := Icc 0 b)).congr_deriv ?_
    simp only [critVFC, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add, Mpoly]
    try rfl
  have hc_cont : ContinuousOn cvec (Icc 0 b) :=
    fun s hs => (hc_deriv_icc s hs).continuousWithinAt
  have hm_cont : ContinuousOn mvec (Icc 0 b) :=
    fun s hs => (hm_deriv s hs).continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_critVFC (n - 1) β) (0 : Fin (n - 1) → ℂ) B
  have hc_mem : ∀ t ∈ Ico (0 : ℝ) b, cvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_mem : ∀ t ∈ Ico (0 : ℝ) b, mvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc_deriv : ∀ t ∈ Ico (0 : ℝ) b,
      HasDerivWithinAt cvec (critVFC (n - 1) β (cvec t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t) := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩
      exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (hc_deriv_icc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hm_deriv_w : ∀ t ∈ Ico (0 : ℝ) b,
      HasDerivWithinAt mvec (critVFC (n - 1) β (mvec t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t) := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩
      exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (hm_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hinit_d : dist (cvec 0) (mvec 0) ≤ 0 := by
    have h0 : cvec 0 = mvec 0 := by
      ext k
      simp only [cvec, mvec, Mpoly, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => critVFC (n - 1) β y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hc_cont hc_deriv hc_mem hm_cont hm_deriv_w hm_mem hinit_d
  intro s hs
  have heq_vec : cvec s = mvec s := dist_le_zero.mp (by simpa only [zero_mul] using hdist s hs)
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

lemma F_critPoly_eq_mobius_roots {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1) :
    ∃ (cF : Fin (n - 1) → ℂ) (v : Fin (n - 1) → ℂ),
      (∀ j : Fin (n - 1), F.derivative.IsRoot (cF j) ∧ v j = F.eval (cF j) ∧ ‖v j‖ ≤ 1) ∧
      ∀ β : ℂ, critPoly (coeffsOf n F) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) 0)) := by
  have hF_eq : polyOf (coeffsOf n F) = F := polyOf_coeffsOf hn hFm hFd hFc
  obtain ⟨cF, hcF⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn hFm hFd) (natDegree_monicDeriv hn hFm hFd)
  let v : Fin (n - 1) → ℂ := fun i => F.eval (cF i)
  have hroot : ∀ i : Fin (n - 1), F.derivative.IsRoot (cF i) := fun i => by
    have h1 : (monicDeriv n F).eval (cF i) = 0 := by
      rw [hcF, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [monicDeriv, eval_mul, eval_C] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  refine ⟨cF, v, fun j => ⟨hroot j, rfl, hFcv (cF j) (hroot j)⟩, fun β => ?_⟩
  have hcp := critPolyOfPoly_eq_prod hn (monic_polyOf hn (coeffsOf n F))
    (natDegree_polyOf hn (coeffsOf n F)) (by rwa [hF_eq])
  change critPolyOfPoly n (polyOf (coeffsOf n F)) = _
  rw [hcp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hF_eq]
  simp [mobiusValC, v]

lemma critVals_bound_of_critPoly_eq_mobius {n : ℕ} (hn : 2 ≤ n) {R₀ : ℝ} (hR₀ : R₀ < 1)
    {β : ℂ} (hβ : ‖β‖ ≤ R₀)
    {a : Fin (n - 1) → ℂ} {v : Fin (n - 1) → ℂ} (hv : ∀ j, ‖v j‖ ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hcp : critPoly a = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) s))) :
    ∀ x : ℂ, (polyOf a).derivative.IsRoot x → ‖(polyOf a).eval x‖ ≤ (1 - R₀)⁻¹ := by
  intro x hx
  have hm := monic_polyOf hn a
  have hd := natDegree_polyOf hn a
  have hc := coeff_sub_one_polyOf hn a
  obtain ⟨cA, hcA⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn hm hd) (natDegree_monicDeriv hn hm hd)
  have hprod := critPolyOfPoly_eq_prod hn hm hd hcA
  have hmonDeriv_zero : (monicDeriv n (polyOf a)).eval x = 0 := by
    rw [monicDeriv, eval_mul, eval_C, hx, mul_zero]
  rw [hcA, eval_prod, Finset.prod_eq_zero_iff] at hmonDeriv_zero
  obtain ⟨j₀, _, hj₀⟩ := hmonDeriv_zero
  have hx_eq : x = cA j₀ := sub_eq_zero.mp (by simpa using hj₀)
  have hcrit_eval : (critPoly a).eval ((polyOf a).eval x) = 0 := by
    change (critPolyOfPoly n (polyOf a)).eval _ = 0
    rw [hprod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hx_eq])
  rw [hcp, eval_prod, Finset.prod_eq_zero_iff] at hcrit_eval
  obtain ⟨k₀, _, hk₀⟩ := hcrit_eval
  have hev : (polyOf a).eval x = mobiusValC β (v k₀) s := sub_eq_zero.mp (by simpa using hk₀)
  rw [hev]
  exact norm_mobiusValC_le hR₀ hβ (hv k₀) hs

lemma hasDerivWithinAt_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {vf : ℝ → E → E} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hfg : f m = g m)
    (hf : ∀ s ∈ Icc a m, HasDerivWithinAt f (vf s (f s)) (Icc a m) s)
    (hg : ∀ s ∈ Icc m b, HasDerivWithinAt g (vf s (g s)) (Icc m b) s) :
    let h := fun s => if s ≤ m then f s else g s
    ∀ s ∈ Icc a b, HasDerivWithinAt h (vf s (h s)) (Icc a b) s := by
  intro h s hs
  have hunion : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc ham hmb).symm
  have hleft_eq : EqOn h f (Icc a m) := fun t ht => if_pos ht.2
  have hright_eq : EqOn h g (Icc m b) := fun t ht => by
    by_cases htm : t ≤ m
    · have heq : t = m := le_antisymm htm ht.1
      subst heq; simp [h, hfg]
    · simp [h, htm]
  rcases lt_trichotomy s m with hsm | rfl | hms
  · have hm_mem : Icc a m ∈ 𝓝[Icc a b] s := by
      refine mem_nhdsWithin.mpr ⟨Iio m, isOpen_Iio, hsm, ?_⟩
      intro t ⟨ht1, ht2⟩
      exact ⟨ht2.1, le_of_lt ht1⟩
    have hf' := (hf s ⟨hs.1, hsm.le⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hleft_eq ht) (hleft_eq ⟨hs.1, hsm.le⟩)
    rw [← hleft_eq ⟨hs.1, hsm.le⟩] at hf'
    exact hf'.mono_of_mem_nhdsWithin hm_mem
  · have hf' := (hf s ⟨ham, le_rfl⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hleft_eq ht) (hleft_eq ⟨ham, le_rfl⟩)
    have hg' := (hg s ⟨le_rfl, hmb⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hright_eq ht) (hright_eq ⟨le_rfl, hmb⟩)
    have hval1 : vf s (f s) = vf s (h s) := by simp [h]
    have hval2 : vf s (g s) = vf s (h s) := by simp [h, hfg]
    rw [hval1] at hf'; rw [hval2] at hg'
    rw [hunion]
    exact hf'.union hg'
  · have hm_mem : Icc m b ∈ 𝓝[Icc a b] s := by
      refine mem_nhdsWithin.mpr ⟨Ioi m, isOpen_Ioi, hms, ?_⟩
      intro t ⟨ht1, ht2⟩
      exact ⟨le_of_lt ht1, ht2.2⟩
    have hg' := (hg s ⟨hms.le, hs.2⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => hright_eq ht) (hright_eq ⟨hms.le, hs.2⟩)
    rw [← hright_eq ⟨hms.le, hs.2⟩] at hg'
    exact hg'.mono_of_mem_nhdsWithin hm_mem

lemma hasDerivWithinAt_singleton_any {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (s : ℝ) :
    HasDerivWithinAt f v (Icc 0 (0 : ℝ)) s := by
  by_cases hs : s = 0
  · subst hs
    have hemp : Icc (0 : ℝ) 0 \ {0} = ∅ := by
      ext x; simp only [mem_diff, mem_Icc, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; exact h2 (le_antisymm h1.2 h1.1)
    rw [hasDerivWithinAt_iff_tendsto_slope, hemp, nhdsWithin_empty]
    exact tendsto_bot
  · have hemp_mem : (∅ : Set ℝ) ∈ 𝓝[Icc (0 : ℝ) 0 \ {s}] s := by
      rw [mem_nhdsWithin]
      refine ⟨{0}ᶜ, isClosed_singleton.isOpen_compl, hs, ?_⟩
      intro x ⟨hx0, hxIcc, _⟩
      exact absurd (le_antisymm hxIcc.2 hxIcc.1) hx0
    have hbot : 𝓝[Icc (0 : ℝ) 0 \ {s}] s = ⊥ := Filter.empty_mem_iff_bot.mp hemp_mem
    rw [hasDerivWithinAt_iff_tendsto_slope, hbot]
    exact tendsto_bot

lemma exists_global_ode_complex_gen {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt1 : R₀ < 1) :
    ∃ R_coeff : ℝ, 0 < R_coeff ∧ ∀ β ∈ closedBall (0 : ℂ) R₀,
      ∃ y : ℝ → Fin (n - 1) → ℂ,
        y 0 = coeffsOf n F ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ‖y s‖ ≤ R_coeff) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (β • remCoeffs (y s)) (Icc 0 1) s) := by
  have hM_pos : 0 ≤ (1 - R₀)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hR₀_lt1).le
  obtain ⟨R_coeff, hR_pos, hR_bd⟩ := exists_coeff_bound_of_critVal_bound hn (M := (1 - R₀)⁻¹) hM_pos
  obtain ⟨_, v, hv_spec, hF_cp⟩ := F_critPoly_eq_mobius_roots hn F hFm hFd hFc hFcv
  have hv_mem : ∀ j, ‖v j‖ ≤ 1 := fun j => (hv_spec j).2.2
  have h0_mem : ‖coeffsOf n F‖ ≤ R_coeff := by
    apply hR_bd
    have hcp0 := hF_cp 0
    have h0_in : ‖(0 : ℂ)‖ ≤ R₀ := by simpa using hR₀_pos.le
    intro x hx
    exact critVals_bound_of_critPoly_eq_mobius hn hR₀_lt1 h0_in hv_mem
      (left_mem_Icc.mpr zero_le_one) hcp0 x hx
  let R_box : ℝ := R_coeff + 1
  have hrem_cont : Continuous (remCoeffs (n := n)) :=
    (differentiable_remCoeffs hn).continuous
  obtain ⟨L_raw, hL_raw⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_box).exists_bound_of_continuousOn
    hrem_cont.continuousOn
  obtain ⟨K_vf, hK_vf⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff1_remCoeffs hn) (0 : Fin (n - 1) → ℂ) R_box
  let L_vf : ℝ≥0 := ⟨max L_raw 1, by positivity⟩
  let N : ℕ := Nat.ceil (L_vf : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN_ge : (L_vf : ℝ) ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  refine ⟨R_coeff, hR_pos, fun β hβ => ?_⟩
  rw [mem_closedBall_zero_iff] at hβ
  have hstep_claim : ∀ k : ℕ, k ≤ N →
      ∃ y : ℝ → Fin (n - 1) → ℂ,
        y 0 = coeffsOf n F ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), ‖y s‖ ≤ R_coeff) ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          HasDerivWithinAt y (β • remCoeffs (y s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s) := by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _ => coeffsOf n F, rfl, fun _ _ => h0_mem, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_div] at hs ⊢
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      exact hasDerivWithinAt_singleton_any _ _ 0
    | succ k ih =>
      obtain ⟨y_prev, hy0, hy_bd, hy_ode⟩ := ih (Nat.le_of_succ_le hkN)
      let tmin : ℝ := (k : ℝ) / (N : ℝ)
      let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have ht0_mem : (0 : ℝ) ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have htmax_le1 : tmax ≤ 1 := by
        dsimp only [tmax]
        rw [div_le_one (by positivity)]
        exact_mod_cast hkN
      let t₀ : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
      let x₀ : Fin (n - 1) → ℂ := y_prev tmin
      have hx₀_bd : ‖x₀‖ ≤ R_coeff := hy_bd tmin ⟨ht0_mem, le_rfl⟩
      have hball_sub : closedBall x₀ ((1 : ℝ≥0) : ℝ) ⊆ closedBall (0 : Fin (n - 1) → ℂ) R_box := by
        intro z hz
        rw [mem_closedBall_iff_norm] at hz
        rw [mem_closedBall_zero_iff]
        calc ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
          _ ≤ 1 + R_coeff := add_le_add hz hx₀_bd
          _ = R_box := by dsimp [R_box]; ring
      let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun _ x => β • remCoeffs x
      have hPL : IsPicardLindelof vf t₀ x₀ 1 0 L_vf K_vf := {
        lipschitzOnWith := fun _ _ => by
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
          rw [dist_eq_norm, dist_eq_norm]
          dsimp only [vf]
          rw [← smul_sub, norm_smul]
          have hβ1 : ‖β‖ ≤ 1 := by linarith
          have hl := hK_vf.dist_le_mul x (hball_sub hx) y (hball_sub hy)
          rw [dist_eq_norm, dist_eq_norm] at hl
          calc ‖β‖ * ‖remCoeffs x - remCoeffs y‖
              ≤ 1 * ((K_vf : ℝ) * ‖x - y‖) := mul_le_mul hβ1 hl (norm_nonneg _) zero_le_one
            _ = (K_vf : ℝ) * ‖x - y‖ := one_mul _
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x hx => by
          dsimp only [vf]
          rw [norm_smul]
          have hβ1 : ‖β‖ ≤ 1 := by linarith
          have hr1 : ‖remCoeffs x‖ ≤ L_raw := hL_raw x (hball_sub hx)
          calc ‖β‖ * ‖remCoeffs x‖ ≤ 1 * (L_vf : ℝ) :=
                mul_le_mul hβ1 (hr1.trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
            _ = (L_vf : ℝ) := one_mul _
        mul_max_le := by
          have hsub : max (tmax - t₀) (t₀ - tmin) = 1 / (N : ℝ) := by
            dsimp only [t₀, tmin, tmax]
            have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
              push_cast; ring
            rw [h1, sub_self, max_eq_left (by positivity)]
          rw [hsub]
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          calc (L_vf : ℝ) * (1 / (N : ℝ)) = (L_vf : ℝ) / (N : ℝ) := by ring
            _ ≤ 1 := (div_le_one hN0).mpr hN_ge
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by norm_num
      }
      obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let y_new : ℝ → Fin (n - 1) → ℂ := fun s => if s ≤ tmin then y_prev s else α s
      have hy_patch := hasDerivWithinAt_patch ht0_mem ht_le (hα0.symm) hy_ode hα_ode
      have hy_cont : ContinuousOn y_new (Icc 0 tmax) := fun s hs => (hy_patch s hs).continuousWithinAt
      have hy_new0 : y_new 0 = coeffsOf n F := by
        dsimp only [y_new]
        rw [if_pos ht0_mem, hy0]
      have hcp_init : critPoly (y_new 0) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) 0)) := by
        rw [hy_new0]; exact hF_cp β
      have hcp_all := critPoly_eq_mobius_of_complex_ode hn hR₀_lt1 hβ (le_trans ht0_mem ht_le) htmax_le1
        hy_cont hy_patch hv_mem hcp_init
      have hy_bd_new : ∀ s ∈ Icc (0 : ℝ) tmax, ‖y_new s‖ ≤ R_coeff := by
        intro s hs
        apply hR_bd
        intro x hx
        exact critVals_bound_of_critPoly_eq_mobius hn hR₀_lt1 hβ hv_mem ⟨hs.1, hs.2.trans htmax_le1⟩
          (hcp_all s hs) x hx
      exact ⟨y_new, hy_new0, hy_bd_new, hy_patch⟩
  obtain ⟨y, hy0, hy_bd, hy_ode⟩ := hstep_claim N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN] at hy_bd hy_ode
  exact ⟨y, hy0, hy_bd, hy_ode⟩

lemma ode_complex_eq_of_sol_gen {n : ℕ} (hn : 2 ≤ n) {β : ℂ} (hβ : ‖β‖ ≤ 1)
    {b : ℝ} (hb0 : 0 ≤ b)
    {y₁ y₂ : ℝ → Fin (n - 1) → ℂ}
    (h1_0 : y₁ 0 = y₂ 0)
    (h1_ode : ∀ s ∈ Icc (0 : ℝ) b, HasDerivWithinAt y₁ (β • remCoeffs (y₁ s)) (Icc 0 b) s)
    (h2_ode : ∀ s ∈ Icc (0 : ℝ) b, HasDerivWithinAt y₂ (β • remCoeffs (y₂ s)) (Icc 0 b) s) :
    ∀ s ∈ Icc (0 : ℝ) b, y₁ s = y₂ s := by
  have hc1 : ContinuousOn y₁ (Icc 0 b) := fun s hs => (h1_ode s hs).continuousWithinAt
  have hc2 : ContinuousOn y₂ (Icc 0 b) := fun s hs => (h2_ode s hs).continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff1_remCoeffs hn) (0 : Fin (n - 1) → ℂ) B
  have hK' : LipschitzOnWith K (fun x : Fin (n - 1) → ℂ => β • remCoeffs (n := n) x) (closedBall (0 : Fin (n - 1) → ℂ) B) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
    have hl := hK.dist_le_mul x hx y hy
    rw [dist_eq_norm, dist_eq_norm] at hl
    calc ‖β‖ * ‖remCoeffs x - remCoeffs y‖ ≤ 1 * ((K : ℝ) * ‖x - y‖) :=
          mul_le_mul hβ hl (norm_nonneg _) zero_le_one
      _ = (K : ℝ) * ‖x - y‖ := one_mul _
  have hm1 : ∀ t ∈ Ico (0 : ℝ) b, y₁ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm2 : ∀ t ∈ Ico (0 : ℝ) b, y₂ t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd1 : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt y₁ (β • remCoeffs (y₁ t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (h1_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hd2 : ∀ t ∈ Ico (0 : ℝ) b, HasDerivWithinAt y₂ (β • remCoeffs (y₂ t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ 𝓝[Ici t] t := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (h2_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ (y : Fin (n - 1) → ℂ) => β • remCoeffs (n := n) y)
    (s := fun _ => closedBall (0 : Fin (n - 1) → ℂ) B)
    (fun _ _ => hK') hc1 hd1 hm1 hc2 hd2 hm2 (by rw [h1_0, dist_self])
  intro s hs
  exact dist_le_zero.mp (by simpa only [zero_mul] using hdist s hs)

lemma remCoeffs_hasDerivAt_linear_exists {n : ℕ} (hn : 2 ≤ n) (β : ℂ)
    {y : ℝ → Fin (n - 1) → ℂ} (hy_cont : ContinuousOn y (Icc 0 1)) :
    ∃ z : ℝ → Fin (n - 1) → ℂ,
      z 0 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z
        (remCoeffs (y s) + β • (fderiv ℂ remCoeffs (y s) (z s))) (Icc 0 1) s) := by
  let L_op : ℝ → (Fin (n - 1) → ℂ) →L[ℂ] (Fin (n - 1) → ℂ) := fun s =>
    β • fderiv ℂ (remCoeffs (n := n)) (y s)
  let c₀ : ℝ → (Fin (n - 1) → ℂ) := fun s => remCoeffs (y s)
  have hrem_cd : ContDiff ℂ 2 (remCoeffs (n := n)) := contDiff_remCoeffs hn
  have hfderiv_cont : Continuous (fun x : Fin (n - 1) → ℂ => fderiv ℂ (remCoeffs (n := n)) x) :=
    hrem_cd.continuous_fderiv (by simp)
  have hL_cont : ContinuousOn (fun s => L_op s) (Icc 0 1) := by
    dsimp only [L_op]
    exact (continuousOn_const (c := β)).smul (hfderiv_cont.continuousOn.comp hy_cont (mapsTo_univ _ _))
  have hc₀_cont : ContinuousOn c₀ (Icc 0 1) :=
    (differentiable_remCoeffs hn).continuous.continuousOn.comp hy_cont (mapsTo_univ _ _)
  obtain ⟨K_op, hK_op⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₀_cont
  let Knn : ℝ≥0 := ⟨max K_op 1, by positivity⟩
  let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun s z => c₀ s + L_op s z
  let N : ℕ := 2 * Nat.ceil (Knn : ℝ) + 2
  have hN_pos : 0 < N := by positivity
  have hN_ge : 2 * (Knn : ℝ) ≤ N := by
    have h1 : (Knn : ℝ) ≤ Nat.ceil (Knn : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) * Nat.ceil (Knn : ℝ) ≤ N := by
      exact_mod_cast (by omega : 2 * Nat.ceil (Knn : ℝ) ≤ 2 * Nat.ceil (Knn : ℝ) + 2)
    linarith
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ z : ℝ → Fin (n - 1) → ℂ, z 0 = 0 ∧
        ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          HasDerivWithinAt z (vf s (z s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s := by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _ => 0, rfl, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_div] at hs ⊢
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      exact hasDerivWithinAt_singleton_any _ _ 0
    | succ k ih =>
      obtain ⟨z_prev, hz0, hz_ode⟩ := ih (Nat.le_of_succ_le hkN)
      let tmin : ℝ := (k : ℝ) / (N : ℝ)
      let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have ht0_mem : (0 : ℝ) ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have htmax_le1 : tmax ≤ 1 := by
        dsimp only [tmax]; rw [div_le_one (by positivity)]; exact_mod_cast hkN
      let t₀ : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
      let x₀ : Fin (n - 1) → ℂ := z_prev tmin
      let C₁ : ℝ := max C₀ 0 + (Knn : ℝ) * ‖x₀‖
      let R_step : ℝ≥0 := ⟨max (2 * C₁ / (N : ℝ)) 1, by positivity⟩
      let M_step : ℝ≥0 := ⟨C₁ + (Knn : ℝ) * (R_step : ℝ), by positivity⟩
      have hPL : IsPicardLindelof vf t₀ x₀ R_step 0 M_step Knn := {
        lipschitzOnWith := fun s hs => by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩
          refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
          rw [dist_eq_norm, dist_eq_norm]
          dsimp only [vf]
          rw [add_sub_add_left_eq_sub, ← map_sub]
          exact (ContinuousLinearMap.le_opNorm (L_op s) (x - y)).trans
            (mul_le_mul_of_nonneg_right ((hK_op s hs01).trans (le_max_left _ _)) (norm_nonneg _))
        continuousOn := fun x _ => by
          have hsub : Icc tmin tmax ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩
          refine (hc₀_cont.mono hsub).add ?_
          exact (hL_cont.mono hsub).clm_apply continuousOn_const
        norm_le := fun s hs x hx => by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩
          rw [mem_closedBall_iff_norm] at hx
          have hx_norm : ‖x‖ ≤ ‖x₀‖ + (R_step : ℝ) := by
            calc ‖x‖ = ‖(x - x₀) + x₀‖ := by ring_nf
              _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
              _ ≤ (R_step : ℝ) + ‖x₀‖ := add_le_add hx le_rfl
              _ = ‖x₀‖ + (R_step : ℝ) := by ring
          dsimp only [vf]
          calc ‖c₀ s + (L_op s) x‖ ≤ ‖c₀ s‖ + ‖(L_op s) x‖ := norm_add_le _ _
            _ ≤ C₀ + ‖L_op s‖ * ‖x‖ := add_le_add (hC₀ s hs01) (ContinuousLinearMap.le_opNorm _ _)
            _ ≤ max C₀ 0 + (Knn : ℝ) * (‖x₀‖ + (R_step : ℝ)) := by
                refine add_le_add (le_max_left _ _) ?_
                exact mul_le_mul ((hK_op s hs01).trans (le_max_left _ _)) hx_norm (norm_nonneg _) (by positivity)
            _ = (M_step : ℝ) := by change _ = C₁ + (Knn : ℝ) * (R_step : ℝ); dsimp only [C₁]; ring
        mul_max_le := by
          have hsub : max (tmax - t₀) (t₀ - tmin) = 1 / (N : ℝ) := by
            dsimp only [t₀, tmin, tmax]
            have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
            rw [h1, sub_self, max_eq_left (by positivity)]
          rw [hsub]
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          have h1 : C₁ * (1 / (N : ℝ)) ≤ (R_step : ℝ) / 2 := by
            have hle : 2 * C₁ / (N : ℝ) ≤ (R_step : ℝ) := le_max_left _ _
            linarith [show C₁ * (1 / (N : ℝ)) = (2 * C₁ / (N : ℝ)) / 2 by ring]
          have h2 : (Knn : ℝ) * (R_step : ℝ) * (1 / (N : ℝ)) ≤ (R_step : ℝ) / 2 := by
            have hKN : (Knn : ℝ) / (N : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hN0 zero_lt_two]
              linarith
            calc (Knn : ℝ) * (R_step : ℝ) * (1 / (N : ℝ)) = ((Knn : ℝ) / (N : ℝ)) * (R_step : ℝ) := by ring
              _ ≤ (1 / 2) * (R_step : ℝ) := mul_le_mul_of_nonneg_right hKN (R_step.2)
              _ = (R_step : ℝ) / 2 := by ring
          calc (M_step : ℝ) * (1 / (N : ℝ))
              = C₁ * (1 / (N : ℝ)) + (Knn : ℝ) * (R_step : ℝ) * (1 / (N : ℝ)) := by
                  rw [show (M_step : ℝ) = C₁ + (Knn : ℝ) * (R_step : ℝ) from rfl]; ring
            _ ≤ (R_step : ℝ) / 2 + (R_step : ℝ) / 2 := add_le_add h1 h2
            _ = ((R_step : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by norm_num
      }
      obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let z_new : ℝ → Fin (n - 1) → ℂ := fun s => if s ≤ tmin then z_prev s else α s
      have hz_patch := hasDerivWithinAt_patch ht0_mem ht_le (hα0.symm) hz_ode hα_ode
      have hz_new0 : z_new 0 = 0 := by dsimp only [z_new]; rw [if_pos ht0_mem, hz0]
      exact ⟨z_new, hz_new0, hz_patch⟩
  obtain ⟨z, hz0, hz_ode⟩ := hstep N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN] at hz_ode
  exact ⟨z, hz0, fun s hs => by
    have hd := hz_ode s hs
    simpa [vf, c₀, L_op] using hd⟩

lemma ode_complex_hasDerivAt_param_gen {n : ℕ} (hn : 2 ≤ n) (F : ℂ[X])
    (hFm : F.Monic) (hFd : F.natDegree = n) (hFc : F.coeff (n - 1) = 0)
    (hFcv : ∀ x : ℂ, F.derivative.IsRoot x → ‖F.eval x‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt1 : R₀ < 1) :
    ∃ (R_coeff : ℝ) (a : ℂ → Fin (n - 1) → ℂ) (cF v : Fin (n - 1) → ℂ),
      0 < R_coeff ∧ (∀ j : Fin (n - 1), F.derivative.IsRoot (cF j) ∧ v j = F.eval (cF j) ∧ ‖v j‖ ≤ 1) ∧
      a 0 = coeffsOf n F ∧ (∀ β ∈ closedBall (0 : ℂ) R₀, ‖a β‖ ≤ R_coeff) ∧
      (∀ β ∈ closedBall (0 : ℂ) R₀, critPoly (a β) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) 1))) ∧
      polyOf (a 0) = F ∧ DifferentiableOn ℂ a (ball (0 : ℂ) R₀) ∧
      (∀ β ∈ closedBall (0 : ℂ) R₀, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ => a ((t : ℂ) * β)) (β • remCoeffs (a ((s : ℂ) * β))) (Icc 0 1) s) ∧
      (∀ β ∈ ball (0 : ℂ) R₀, ∀ k : Fin (n - 1), HasDerivAt (fun w => a w k) (remCoeffs (a β) k) β) := by
  classical
  obtain ⟨R_coeff, hR_pos, hex⟩ := exists_global_ode_complex_gen hn F hFm hFd hFc hFcv hR₀_pos hR₀_lt1
  obtain ⟨cF, v, hv_spec, hF_cp⟩ := F_critPoly_eq_mobius_roots hn F hFm hFd hFc hFcv
  let y_raw : ℂ → ℝ → Fin (n - 1) → ℂ := fun β => if h : β ∈ closedBall (0 : ℂ) R₀ then (hex β h).choose else fun _ => coeffsOf n F
  have hy_prop : ∀ β (hβ : β ∈ closedBall (0 : ℂ) R₀), y_raw β 0 = coeffsOf n F ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ‖y_raw β s‖ ≤ R_coeff) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (y_raw β) (β • remCoeffs (y_raw β s)) (Icc 0 1) s) :=
    fun β hβ => by dsimp only [y_raw]; rw [dif_pos hβ]; exact (hex β hβ).choose_spec
  let a : ℂ → Fin (n - 1) → ℂ := fun β => y_raw β 1
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) R₀ := mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hR₀_pos.le)
  have ha0 : a 0 = coeffsOf n F :=
    ode_complex_eq_of_sol_gen hn (by simp) zero_le_one (hy_prop 0 h0_mem).1 (hy_prop 0 h0_mem).2.2
      (y₂ := fun _ => coeffsOf n F)
      (fun s _ => by rw [zero_smul]; exact hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (coeffsOf n F))
      1 (right_mem_Icc.mpr zero_le_one)
  have hcp_beta : ∀ β ∈ closedBall (0 : ℂ) R₀, critPoly (a β) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) 1)) := fun β hβ =>
    critPoly_eq_mobius_of_complex_ode hn hR₀_lt1 (mem_closedBall_zero_iff.mp hβ) zero_le_one le_rfl
      (fun s hs => ((hy_prop β hβ).2.2 s hs).continuousWithinAt) (hy_prop β hβ).2.2 (fun j => (hv_spec j).2.2)
      (by rw [(hy_prop β hβ).1]; exact hF_cp β) 1 (right_mem_Icc.mpr zero_le_one)
  have hrem_cont : Continuous (remCoeffs (n := n)) := (differentiable_remCoeffs hn).continuous
  obtain ⟨L_rem, hL_rem⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn hrem_cont.continuousOn
  obtain ⟨K_rem, hK_rem⟩ := lipschitzOnWith_closedBall_of_contDiff (contDiff1_remCoeffs hn) (0 : Fin (n - 1) → ℂ) R_coeff
  have hfd_cont : Continuous (fun x : Fin (n - 1) → ℂ => fderiv ℂ (remCoeffs (n := n)) x) := (contDiff_remCoeffs hn).continuous_fderiv (by simp)
  have hfd_cd1 : ContDiff ℂ 1 (fun x : Fin (n - 1) → ℂ => fderiv ℂ (remCoeffs (n := n)) x) := (contDiff_remCoeffs hn).fderiv_right (by norm_num)
  obtain ⟨K_fd, hK_fd⟩ := lipschitzOnWith_closedBall_of_contDiff hfd_cd1 (0 : Fin (n - 1) → ℂ) R_coeff
  obtain ⟨M_fd, hM_fd⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn hfd_cont.continuousOn
  have hIco_nhds : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := fun ht =>
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun u hu => ⟨le_trans ht.1 hu.2, le_of_lt hu.1⟩⟩
  have hy_lip : ∀ β₁ ∈ closedBall (0 : ℂ) R₀, ∀ β₂ ∈ closedBall (0 : ℂ) R₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ‖y_raw β₁ s - y_raw β₂ s‖ ≤ gronwallBound 0 K_rem (max L_rem 0 * ‖β₁ - β₂‖) s := by
    intro β₁ hβ₁ β₂ hβ₂ s hs; have hp1 := hy_prop β₁ hβ₁; have hp2 := hy_prop β₂ hβ₂
    have hK' : LipschitzOnWith K_rem (fun x : Fin (n - 1) → ℂ => β₁ • remCoeffs (n := n) x) (closedBall (0 : Fin (n - 1) → ℂ) R_coeff) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
      have hl := hK_rem.dist_le_mul x hx y hy; rw [dist_eq_norm, dist_eq_norm] at hl
      exact (mul_le_mul (by rw [mem_closedBall_zero_iff] at hβ₁; linarith) hl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdist := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ (x : Fin (n - 1) → ℂ) => β₁ • remCoeffs (n := n) x)
      (s := fun _ => closedBall (0 : Fin (n - 1) → ℂ) R_coeff)
      (εf := 0) (εg := max L_rem 0 * ‖β₁ - β₂‖)
      (fun _ _ => hK')
      (fun t ht => (hp1.2.2 t ht).continuousWithinAt) (fun t ht => (hp1.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
      (fun _ _ => (dist_self _).le) (fun t ht => mem_closedBall_zero_iff.mpr (hp1.2.1 t (Ico_subset_Icc_self ht)))
      (fun t ht => (hp2.2.2 t ht).continuousWithinAt) (fun t ht => (hp2.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
      (fun t ht => by
        rw [dist_eq_norm, ← sub_smul, norm_smul, norm_sub_rev]
        exact (mul_le_mul_of_nonneg_left ((hL_rem _ (mem_closedBall_zero_iff.mpr (hp2.2.1 t (Ico_subset_Icc_self ht)))).trans (le_max_left L_rem 0)) (norm_nonneg _)).trans_eq (mul_comm _ _))
      (fun t ht => mem_closedBall_zero_iff.mpr (hp2.2.1 t (Ico_subset_Icc_self ht))) (by rw [hp1.1, hp2.1, dist_self])
    have hg_eq := hdist s hs; rwa [dist_eq_norm, sub_zero, zero_add] at hg_eq
  have ha_diff : DifferentiableOn ℂ a (ball (0 : ℂ) R₀) := by
    intro β₀ hβ₀; have hβ₀_cb := ball_subset_closedBall hβ₀; have hp0 := hy_prop β₀ hβ₀_cb
    have hc0 : ContinuousOn (y_raw β₀) (Icc 0 1) := fun s hs => (hp0.2.2 s hs).continuousWithinAt
    obtain ⟨z, hz0, hz_ode⟩ := remCoeffs_hasDerivAt_linear_exists hn β₀ hc0
    let K_lin : ℝ≥0 := ⟨max M_fd 0, by positivity⟩
    let C_lip_val : ℝ := if (K_rem : ℝ) = 0 then max L_rem 0 else max L_rem 0 / (K_rem : ℝ) * (Real.exp (K_rem : ℝ) - 1)
    have hC_lip_nn : 0 ≤ C_lip_val := by
      dsimp [C_lip_val]; split_ifs with hK0
      · exact le_max_right _ _
      · have : 0 < (K_rem : ℝ) := lt_of_le_of_ne K_rem.2 (Ne.symm hK0)
        have : 0 ≤ Real.exp (K_rem : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity)); positivity
    have hy_lip_s : ∀ β ∈ ball (0 : ℂ) R₀, ∀ s ∈ Icc (0 : ℝ) 1, ‖y_raw β s - y_raw β₀ s‖ ≤ C_lip_val * ‖β - β₀‖ := fun β hβ s hs => by
      have h1 := hy_lip β (ball_subset_closedBall hβ) β₀ hβ₀_cb s hs
      by_cases hK0 : (K_rem : ℝ) = 0
      · simp only [gronwallBound_K0, hK0, zero_add, C_lip_val, ↓reduceIte] at h1 ⊢
        exact h1.trans ((mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq (mul_one _))
      · simp only [gronwallBound_of_K_ne_0 hK0, zero_mul, zero_add, C_lip_val, hK0, ↓reduceIte] at h1 ⊢
        have hpos : 0 < (K_rem : ℝ) := lt_of_le_of_ne K_rem.2 (Ne.symm hK0)
        have hexp : Real.exp ((K_rem : ℝ) * s) - 1 ≤ Real.exp (K_rem : ℝ) - 1 := by gcongr; nlinarith [hs.2]
        exact (h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)
    let C_err : ℝ := (K_rem : ℝ) * C_lip_val + (K_fd : ℝ) * C_lip_val ^ 2
    let C_tot : ℝ := if (K_lin : ℝ) = 0 then C_err else C_err / (K_lin : ℝ) * (Real.exp (K_lin : ℝ) - 1)
    have hC_err_nn : 0 ≤ C_err := by positivity
    have hE_bd : ∀ β ∈ ball (0 : ℂ) R₀, ‖a β - a β₀ - (β - β₀) • z 1‖ ≤ C_tot * ‖β - β₀‖ ^ 2 := fun β hβ => by
      let h : ℂ := β - β₀; let E : ℝ → Fin (n - 1) → ℂ := fun s => (y_raw β s - y_raw β₀ s) - h • z s
      have hpβ := hy_prop β (ball_subset_closedBall hβ)
      let v_op : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun s w => β₀ • fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ s) w
      have hv_lip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K_lin (v_op t) univ := fun t ht => LipschitzOnWith.of_dist_le_mul fun w₁ _ w₂ _ => by
        rw [dist_eq_norm, dist_eq_norm]; dsimp [v_op]; rw [← smul_sub, norm_smul, ← map_sub]
        have hfd_n := hM_fd _ (mem_closedBall_zero_iff.mpr (hp0.2.1 t (Ico_subset_Icc_self ht)))
        exact (mul_le_mul (by rw [mem_closedBall_zero_iff] at hβ₀_cb; linarith) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]; exact mul_le_mul_of_nonneg_right (hfd_n.trans (le_max_left _ _)) (norm_nonneg _))
      let E' : ℝ → Fin (n - 1) → ℂ := fun s => (β • remCoeffs (y_raw β s) - β₀ • remCoeffs (y_raw β₀ s)) -
        h • (remCoeffs (y_raw β₀ s) + β₀ • fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ s) (z s))
      have hE_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt E (E' t) (Ici t) t := fun t ht =>
        (((hpβ.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht)).sub
          ((hp0.2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))).sub
          (((hz_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht)).const_smul h)
      have hE_err : ∀ t ∈ Ico (0 : ℝ) 1, dist (E' t) (v_op t (E t)) ≤ C_err * ‖h‖ ^ 2 := fun t ht => by
        have ht1 := Ico_subset_Icc_self ht
        have heq : E' t - v_op t (E t) = h • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t)) +
            β₀ • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t) - fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ t) (y_raw β t - y_raw β₀ t)) := by
          dsimp [E', v_op, E, h]; ext k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul]; ring
        rw [dist_eq_norm, heq]
        have hmem_b : y_raw β t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff := mem_closedBall_zero_iff.mpr (hpβ.2.1 t ht1)
        have hmem_0 : y_raw β₀ t ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff := mem_closedBall_zero_iff.mpr (hp0.2.1 t ht1)
        have hlip_y := hy_lip_s β hβ t ht1
        have hT1 : ‖h • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t))‖ ≤ (K_rem : ℝ) * C_lip_val * ‖h‖ ^ 2 := by
          rw [norm_smul]; have hl := hK_rem.dist_le_mul (y_raw β t) hmem_b (y_raw β₀ t) hmem_0; rw [dist_eq_norm, dist_eq_norm] at hl
          exact (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hlip_y K_rem.2)) (norm_nonneg _)).trans_eq (by ring)
        have hT2 : ‖β₀ • (remCoeffs (y_raw β t) - remCoeffs (y_raw β₀ t) -
            fderiv ℂ (remCoeffs (n := n)) (y_raw β₀ t) (y_raw β t - y_raw β₀ t))‖ ≤ (K_fd : ℝ) * C_lip_val ^ 2 * ‖h‖ ^ 2 := by
          rw [norm_smul]
          let y₀ := y_raw β₀ t; let y₁ := y_raw β t; let seg := segment ℝ y₀ y₁
          have hseg_sub := (convex_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).segment_subset hmem_0 hmem_b
          let g_rem : (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun x => remCoeffs x - fderiv ℂ (remCoeffs (n := n)) y₀ x
          have hg_deriv : ∀ x ∈ seg, HasFDerivWithinAt g_rem
              ((fderiv ℂ (remCoeffs (n := n)) x - fderiv ℂ (remCoeffs (n := n)) y₀).restrictScalars ℝ) seg x := fun x _ =>
            (((differentiable_remCoeffs hn x).hasFDerivAt.restrictScalars ℝ).sub
              ((fderiv ℂ (remCoeffs (n := n)) y₀).hasFDerivAt.restrictScalars ℝ)).hasFDerivWithinAt
          have hg_bd : ∀ x ∈ seg,
              ‖(fderiv ℂ (remCoeffs (n := n)) x - fderiv ℂ (remCoeffs (n := n)) y₀).restrictScalars ℝ‖ ≤ (K_fd : ℝ) * ‖y₁ - y₀‖ := fun x hx => by
            change ‖fderiv ℂ (remCoeffs (n := n)) x - fderiv ℂ (remCoeffs (n := n)) y₀‖ ≤ _
            have hl := hK_fd.dist_le_mul x (hseg_sub hx) y₀ hmem_0; rw [dist_eq_norm, dist_eq_norm] at hl
            have hx_sub : ‖x - y₀‖ ≤ ‖y₁ - y₀‖ := by
              rcases hx with ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩
              have heq_s : (a₁ • y₀ + b₁ • y₁) - y₀ = b₁ • (y₁ - y₀) := by
                conv_lhs => rhs; rw [← one_smul ℝ y₀, ← hab₁]
                simp only [add_smul, smul_sub]; abel
              rw [heq_s, norm_smul, Real.norm_of_nonneg hb₁]
              exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
            exact hl.trans (mul_le_mul_of_nonneg_left hx_sub K_fd.2)
          have hmv := (convex_segment y₀ y₁).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bd
            (left_mem_segment ℝ y₀ y₁) (right_mem_segment ℝ y₀ y₁)
          have hgeq : g_rem y₁ - g_rem y₀ = remCoeffs y₁ - remCoeffs y₀ - fderiv ℂ (remCoeffs (n := n)) y₀ (y₁ - y₀) := by
            dsimp only [g_rem]; rw [map_sub]; abel
          rw [hgeq] at hmv
          have hβ₀_n : ‖β₀‖ ≤ 1 := by rw [mem_closedBall_zero_iff] at hβ₀_cb; linarith
          have hsq : ‖y₁ - y₀‖ * ‖y₁ - y₀‖ ≤ (C_lip_val * ‖h‖) ^ 2 := by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hlip_y 2
          calc ‖β₀‖ * ‖remCoeffs y₁ - remCoeffs y₀ - fderiv ℂ (remCoeffs (n := n)) y₀ (y₁ - y₀)‖
              ≤ 1 * ((K_fd : ℝ) * ‖y₁ - y₀‖ * ‖y₁ - y₀‖) := mul_le_mul hβ₀_n hmv (norm_nonneg _) zero_le_one
            _ ≤ (K_fd : ℝ) * (C_lip_val * ‖h‖) ^ 2 := by rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hsq K_fd.2
            _ = (K_fd : ℝ) * C_lip_val ^ 2 * ‖h‖ ^ 2 := by ring
        exact (norm_add_le _ _).trans (by linarith [hT1, hT2])
      have hE_cont : ContinuousOn E (Icc 0 1) :=
        ((ContinuousOn.sub (fun s hs => (hpβ.2.2 s hs).continuousWithinAt) hc0).sub
          ((continuousOn_const (c := h)).smul (fun s hs => (hz_ode s hs).continuousWithinAt)))
      have h1 := (dist_le_of_approx_trajectories_ODE_of_mem (v := v_op) (s := fun _ => univ)
        (εf := C_err * ‖h‖ ^ 2) (εg := 0) hv_lip hE_cont
        hE_deriv hE_err (fun _ _ => trivial) continuousOn_const (fun t _ => hasDerivWithinAt_const t (Ici t) (0 : Fin (n - 1) → ℂ))
        (fun t _ => by dsimp only [v_op]; rw [map_zero, smul_zero]; exact (dist_self (0 : Fin (n - 1) → ℂ)).le) (fun _ _ => trivial)
        (by dsimp [E]; rw [hpβ.1, hp0.1, hz0, sub_self, smul_zero, sub_self, dist_self])) 1 (right_mem_Icc.mpr zero_le_one)
      dsimp only [E] at h1; rw [dist_zero_right] at h1
      change ‖a β - a β₀ - h • z 1‖ ≤ _ at h1
      dsimp only [C_tot] at h1 ⊢
      by_cases hK0 : (K_lin : ℝ) = 0
      · simp only [gronwallBound_K0, hK0, add_zero, sub_zero, mul_one, ↓reduceIte] at h1 ⊢; simpa [h] using h1
      · simp only [gronwallBound_of_K_ne_0 hK0, add_zero, sub_zero, mul_one, hK0, ↓reduceIte] at h1 ⊢
        exact h1.trans_eq (by ring)
    have hhas : HasDerivAt a (z 1) β₀ := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc; rw [Metric.eventually_nhds_iff]
      refine ⟨min (R₀ - ‖β₀‖) (c / (max C_tot 1)), lt_min (sub_pos.mpr (mem_ball_zero_iff.mp hβ₀)) (div_pos hc (by positivity)), fun {h} hh => ?_⟩
      rw [dist_zero_right] at hh
      have hbd := hE_bd (β₀ + h) (mem_ball_zero_iff.mpr ((norm_add_le β₀ h).trans_lt (by linarith [hh.trans_le (min_le_left _ _)])))
      simp only [add_sub_cancel_left] at hbd
      have hC_le : C_tot * ‖h‖ ≤ c := (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        ((le_div_iff₀' (by positivity : 0 < max C_tot 1)).mp (hh.trans_le (min_le_right _ _)).le)
      exact hbd.trans ((by rw [mul_assoc, sq] : C_tot * ‖h‖ ^ 2 = (C_tot * ‖h‖) * ‖h‖).le.trans (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)))
    exact hhas.differentiableAt.differentiableWithinAt
  have hy_rescale : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ s ∈ Icc (0 : ℝ) 1, y_raw β s = a ((s : ℂ) * β) := fun β hβ s₀ hs₀ => by
    have hsβ_mem : (s₀ : ℂ) * β ∈ closedBall (0 : ℂ) R₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₀.1]
      exact (mul_le_mul hs₀.2 (mem_closedBall_zero_iff.mp hβ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h1 := hy_prop β hβ; have h2 := hy_prop ((s₀ : ℂ) * β) hsβ_mem
    let u₁ : ℝ → Fin (n - 1) → ℂ := fun t => y_raw β (s₀ * t)
    have hu₁_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u₁ (((s₀ : ℂ) * β) • remCoeffs (u₁ t)) (Icc 0 1) t := fun t ht => by
      have hcomp := (h1.2.2 (s₀ * t) ⟨mul_nonneg hs₀.1 ht.1, mul_le_one₀ hs₀.2 ht.1 ht.2⟩).scomp t
        (((hasDerivAt_id t).const_mul s₀).hasDerivWithinAt.congr_deriv (by ring))
        (fun x (hx : x ∈ Icc (0 : ℝ) 1) => ⟨mul_nonneg hs₀.1 hx.1, mul_le_one₀ hs₀.2 hx.1 hx.2⟩)
      refine hcomp.congr_deriv ?_; dsimp [u₁]
      rw [← Complex.coe_smul, smul_smul, mul_comm]
    simpa [u₁, a] using ode_complex_eq_of_sol_gen hn (by rw [mem_closedBall_zero_iff] at hsβ_mem; linarith) zero_le_one
      (by simp [u₁, h1.1, h2.1]) hu₁_ode h2.2.2 1 (right_mem_Icc.mpr zero_le_one)
  have ha_ray_ode : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => a ((t : ℂ) * β)) (β • remCoeffs (a ((s : ℂ) * β))) (Icc 0 1) s := fun β hβ s hs => by
    have h2 := ((hy_prop β hβ).2.2 s hs).congr (fun t ht => (hy_rescale β hβ t ht).symm) (hy_rescale β hβ s hs).symm
    rwa [hy_rescale β hβ s hs] at h2
  have ha_deriv_ball : ∀ β ∈ ball (0 : ℂ) R₀, ∀ k : Fin (n - 1), HasDerivAt (fun w => a w k) (remCoeffs (a β) k) β := by
    intro β hβ k
    have hda := (differentiableAt_pi.mp (ha_diff.differentiableAt (isOpen_ball.mem_nhds hβ))) k
    have hderiv_nz : ∀ w ∈ ball (0 : ℂ) R₀, w ≠ 0 → deriv (fun u => a u k) w = remCoeffs (a w) k := fun w hw hw0 => by
      have hw_da := (differentiableAt_pi.mp (ha_diff.differentiableAt (isOpen_ball.mem_nhds hw))) k
      have hray := (hasDerivWithinAt_pi.mp (ha_ray_ode w (ball_subset_closedBall hw) 1 (right_mem_Icc.mpr zero_le_one))) k
      have hw1 : Complex.ofRealCLM 1 * w = w := by simp
      have hf_at : HasFDerivAt (fun x => a x k)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun u => a u k) w)).restrictScalars ℝ)
          (Complex.ofRealCLM 1 * w) := by
        rw [hw1]; exact hw_da.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hchain := hf_at.comp_hasDerivWithinAt 1
        (((Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const w).hasDerivWithinAt (s := Icc 0 1))
      have hchain' : HasDerivWithinAt (fun t : ℝ => a ((t : ℂ) * w) k) (w * deriv (fun u => a u k) w) (Icc 0 1) 1 :=
        hchain.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm])
      have hray' : HasDerivWithinAt (fun t : ℝ => a ((t : ℂ) * w) k) (w * remCoeffs (a w) k) (Icc 0 1) 1 := by
        simpa [Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] using hray
      exact mul_left_cancel₀ hw0 ((uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv _ hchain' hray')
    have hderiv_eq : deriv (fun w => a w k) β = remCoeffs (a β) k := by
      by_cases hβ0 : β = 0
      · subst hβ0
        have hcontL := (((differentiableOn_pi.mp ha_diff k).analyticOnNhd isOpen_ball) 0 (mem_ball_self hR₀_pos)).deriv.continuousAt
        have hcontR := ((continuous_apply k).comp hrem_cont).continuousAt.comp (ha_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR₀_pos)))
        have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), deriv (fun u => a u k) w = remCoeffs (a w) k := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds (mem_ball_self hR₀_pos)), self_mem_nhdsWithin] with w hw hw0
          exact hderiv_nz w hw hw0
        exact tendsto_nhds_unique_of_frequently_eq hcontL.continuousWithinAt hcontR.continuousWithinAt hev.frequently
      · exact hderiv_nz β hβ hβ0
    exact hderiv_eq ▸ hda.hasDerivAt
  exact ⟨R_coeff, a, cF, v, hR_pos, hv_spec, ha0, fun β hβ => (hy_prop β hβ).2.1 1 (right_mem_Icc.mpr zero_le_one),
    hcp_beta, by rw [ha0]; exact polyOf_coeffsOf hn hFm hFd hFc, ha_diff, ha_ray_ode, ha_deriv_ball⟩

lemma norm_mobius_disk_le_one {β v : ℂ} (hβ : ‖β‖ < 1) (hv : ‖v‖ ≤ 1) :
    1 - β * v ≠ 0 ∧ ‖(v - starRingEnd ℂ β) / (1 - β * v)‖ ≤ 1 := by
  have hprod : ‖β * v‖ < 1 := by
    rw [norm_mul]
    calc ‖β‖ * ‖v‖ ≤ ‖β‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ < 1 := by linarith
  have hden : 1 - β * v ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = β * v := sub_eq_zero.mp h0
    have hn : ‖(1 : ℂ)‖ < 1 := by rw [h1]; exact hprod
    simp at hn
  refine ⟨hden, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have hdiff : Complex.normSq (1 - β * v) - Complex.normSq (v - starRingEnd ℂ β) =
      (1 - Complex.normSq β) * (1 - Complex.normSq v) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h1β : 0 ≤ 1 - Complex.normSq β := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg β]
  have h1v : 0 ≤ 1 - Complex.normSq v := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg v]
  linarith [mul_nonneg h1β h1v]

end ComplexMobiusGeneral
end MobiusFamilyBase

section QuotFlowAndTaylor

open Matrix Metric Set Filter Topology

section QuotPolySection

noncomputable def quotPolyRec (n : ℕ) (a : Fin (n - 1) → ℂ) : ℕ → ℂ[X]
  | 0 => 0
  | k + 1 =>
      let m := n + 1 - k
      let c := (n : ℂ)⁻¹ * ((polyOf a ^ 2 - (polyOf a).derivative * quotPolyRec n a k).coeff (n - 1 + m))
      quotPolyRec n a k + C c * X ^ m

noncomputable def quotPoly (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  C (n : ℂ)⁻¹ * (p ^ 2 /ₘ monicDeriv n p)

lemma natDegree_quotPolyRec_le {n : ℕ} (a : Fin (n - 1) → ℂ) :
    ∀ k : ℕ, (quotPolyRec n a k).natDegree ≤ n + 1 := by
  intro k
  induction k with
  | zero => simp [quotPolyRec]
  | succ k ih =>
    dsimp only [quotPolyRec]
    refine (natDegree_add_le _ _).trans (max_le ih ?_)
    refine (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma quotPolyRec_rem_coeff_eq_zero {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    ∀ k : ℕ, k ≤ n + 2 → ∀ j : ℕ, 2 * n + 1 ≤ j + k →
      (polyOf a ^ 2 - (polyOf a).derivative * quotPolyRec n a k).coeff j = 0 := by
  intro k hk
  have hp_m := monic_polyOf hn a
  have hp_d := natDegree_polyOf hn a
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpd_d : (polyOf a).derivative.natDegree = n - 1 :=
    natDegree_derivative_of_monic hn hp_m hp_d
  have hpd_lead : (polyOf a).derivative.coeff (n - 1) = (n : ℂ) := by
    rw [coeff_derivative, show n - 1 + 1 = n by omega]
    have hlead : (polyOf a).coeff n = 1 := by
      simpa [leadingCoeff, hp_d] using hp_m.leadingCoeff
    rw [hlead, one_mul]
    exact_mod_cast (by omega : n - 1 + 1 = n)
  induction k with
  | zero =>
    intro j hj
    simp only [quotPolyRec, mul_zero, sub_zero]
    apply coeff_eq_zero_of_natDegree_lt
    have hdeg2 : (polyOf a ^ 2).natDegree ≤ 2 * n := by
      calc (polyOf a ^ 2).natDegree ≤ 2 * (polyOf a).natDegree := natDegree_pow_le
        _ = 2 * n := by rw [hp_d]
    omega
  | succ k ih =>
    intro j hj
    dsimp only [quotPolyRec]
    let m : ℕ := n + 1 - k
    let c : ℂ := (n : ℂ)⁻¹ * ((polyOf a ^ 2 - (polyOf a).derivative * quotPolyRec n a k).coeff (n - 1 + m))
    have hsub : polyOf a ^ 2 - (polyOf a).derivative * (quotPolyRec n a k + C c * X ^ m) =
        (polyOf a ^ 2 - (polyOf a).derivative * quotPolyRec n a k) -
          C c * ((polyOf a).derivative * X ^ m) := by ring
    rw [hsub, coeff_sub, coeff_C_mul, coeff_mul_X_pow']
    have hkj : 2 * n + 1 ≤ (j + 1) + k := by omega
    by_cases hgt : 2 * n - k < j
    · have hj_ge : 2 * n + 1 ≤ j + k := by omega
      have h1 := ih (by omega) j hj_ge
      have hnot : ¬ m ≤ j ∨ (j - m > n - 1) := by
        by_cases hmj : m ≤ j
        · right; dsimp only [m]; omega
        · left; exact hmj
      rcases hnot with hmj | hgt_d
      · simp [hmj, h1]
      · have hc0 : (polyOf a).derivative.coeff (j - m) = 0 :=
          coeff_eq_zero_of_natDegree_lt (by omega)
        have hmj' : m ≤ j := by omega
        simp [hmj', hc0, h1]
    · have hj_eq : j = 2 * n - k := by omega
      have hm_le : m ≤ j := by dsimp only [m]; omega
      have hjm : j - m = n - 1 := by dsimp only [m]; omega
      have hnm : n - 1 + m = j := by dsimp only [m]; omega
      simp only [hm_le, ↓reduceIte, hjm, hpd_lead]
      dsimp only [c]
      rw [mul_right_comm ((n : ℂ)⁻¹), inv_mul_cancel₀ hn_ne, one_mul, hnm, sub_self]

lemma quotPoly_eq_quotPolyRec {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    quotPoly n (polyOf a) = quotPolyRec n a (n + 2) ∧
    polyOf a ^ 2 = (polyOf a).derivative * quotPoly n (polyOf a) + (polyOf a ^ 2 %ₘ monicDeriv n (polyOf a)) ∧
    ∀ z : ℂ, (polyOf a ^ 2 %ₘ monicDeriv n (polyOf a)).eval z = ∑ k : Fin (n - 1), remCoeffs a k * z ^ (k : ℕ) := by
  have hp_m := monic_polyOf hn a
  have hp_d := natDegree_polyOf hn a
  have hmd_m := monic_monicDeriv hn hp_m hp_d
  have hmd_d := natDegree_monicDeriv hn hp_m hp_d
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Q := quotPolyRec n a (n + 2)
  let R := polyOf a ^ 2 - (polyOf a).derivative * Q
  have hR_zero : ∀ j, n - 1 ≤ j → R.coeff j = 0 := fun j hj =>
    quotPolyRec_rem_coeff_eq_zero hn a (n + 2) le_rfl j (by omega)
  have hR_deg : R.degree < (monicDeriv n (polyOf a)).degree := by
    rw [degree_eq_natDegree hmd_m.ne_zero, hmd_d]
    rw [degree_lt_iff_coeff_zero]
    exact hR_zero
  have hmul_id : R + monicDeriv n (polyOf a) * (C (n : ℂ) * Q) = polyOf a ^ 2 := by
    have hmd_eq : monicDeriv n (polyOf a) = C (n : ℂ)⁻¹ * (polyOf a).derivative := by
      rw [monicDeriv_eq_mul_inv_leadingCoeff hn hp_m hp_d,
        leadingCoeff_derivative_of_monic hn hp_m hp_d, mul_comm]
    dsimp only [R]
    rw [hmd_eq]
    have hcn : C (n : ℂ)⁻¹ * C (n : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hn_ne, C_1]
    calc polyOf a ^ 2 - (polyOf a).derivative * Q + C (n : ℂ)⁻¹ * (polyOf a).derivative * (C (n : ℂ) * Q)
        = polyOf a ^ 2 - (polyOf a).derivative * Q + (C (n : ℂ)⁻¹ * C (n : ℂ)) * ((polyOf a).derivative * Q) := by ring
      _ = polyOf a ^ 2 := by rw [hcn, one_mul]; ring
  obtain ⟨hdiv, hmod⟩ := div_modByMonic_unique (C (n : ℂ) * Q) R hmd_m ⟨hmul_id, hR_deg⟩
  have hq_eq : quotPoly n (polyOf a) = Q := by
    unfold quotPoly
    rw [hdiv, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn_ne, C_1, one_mul]
  refine ⟨hq_eq, ?_, ?_⟩
  · have hmd_eq : monicDeriv n (polyOf a) = C (n : ℂ)⁻¹ * (polyOf a).derivative := by
      rw [monicDeriv_eq_mul_inv_leadingCoeff hn hp_m hp_d,
        leadingCoeff_derivative_of_monic hn hp_m hp_d, mul_comm]
    calc polyOf a ^ 2
        = R + monicDeriv n (polyOf a) * (C (n : ℂ) * Q) := hmul_id.symm
      _ = (polyOf a ^ 2 %ₘ monicDeriv n (polyOf a)) +
            (C (n : ℂ)⁻¹ * (polyOf a).derivative) * (C (n : ℂ) * quotPoly n (polyOf a)) := by
            rw [hmod, hmd_eq, hq_eq]
      _ = (C (n : ℂ)⁻¹ * C (n : ℂ)) * ((polyOf a).derivative * quotPoly n (polyOf a)) +
            (polyOf a ^ 2 %ₘ monicDeriv n (polyOf a)) := by ring
      _ = (polyOf a).derivative * quotPoly n (polyOf a) + (polyOf a ^ 2 %ₘ monicDeriv n (polyOf a)) := by
            rw [← C_mul, inv_mul_cancel₀ hn_ne, C_1, one_mul]
  · intro z
    rw [hmod, eval_eq_sum_range]
    have hR_nd : R.natDegree < n - 1 ∨ R = 0 := by
      by_cases h0 : R = 0
      · exact Or.inr h0
      · left
        exact (natDegree_lt_iff_degree_lt h0).mpr (by rw [degree_eq_natDegree hmd_m.ne_zero, hmd_d] at hR_deg; exact hR_deg)
    have hsub_sum : ∑ j ∈ Finset.range (R.natDegree + 1), R.coeff j * z ^ j =
        ∑ j ∈ Finset.range (n - 1), R.coeff j * z ^ j := by
      rcases hR_nd with hlt | hR0
      · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro j _ hjn
        rw [Finset.mem_range] at hjn
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      · rw [hR0]; simp
    rw [hsub_sum, ← Fin.sum_univ_eq_sum_range (fun k => R.coeff k * z ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← hmod]
    dsimp only [remCoeffs]
    rw [Polynomial.mod_def]
    rw [← monicDeriv_eq_mul_inv_leadingCoeff hn hp_m hp_d]

lemma quotPoly_leading_coeffs {n : ℕ} (hn : 2 ≤ n) (a : Fin (n - 1) → ℂ) :
    (quotPoly n (polyOf a)).natDegree ≤ n + 1 ∧
    (quotPoly n (polyOf a)).coeff (n + 1) = (n : ℂ)⁻¹ ∧
    (quotPoly n (polyOf a)).coeff n = 0 := by
  have hq := (quotPoly_eq_quotPolyRec hn a).1
  rw [hq]
  have hstep : ∀ k : ℕ, 2 ≤ k → k ≤ n + 2 →
      ∀ r, n ≤ r → (quotPolyRec n a k).coeff r = (quotPolyRec n a 2).coeff r := by
    intro k hk2 hk r hr
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hlt : k < 2
      · have : k = 1 := by omega
        subst this
        rfl
      · conv_lhs => dsimp only [quotPolyRec]
        rw [coeff_add, coeff_C_mul_X_pow, ih (by omega : 2 ≤ k) (by omega)]
        have hne : n + 1 - k ≠ r := by omega
        rw [if_neg hne.symm, add_zero]
  have hc2 : ∀ r, n ≤ r → (quotPolyRec n a (n + 2)).coeff r = (quotPolyRec n a 2).coeff r :=
    hstep (n + 2) (by omega) le_rfl
  have h01 : quotPolyRec n a 1 = C (n : ℂ)⁻¹ * X ^ (n + 1) := by
    have hp_m := monic_polyOf hn a
    have hp_d := natDegree_polyOf hn a
    have hlead : (polyOf a).coeff n = 1 := by
      simpa [leadingCoeff, hp_d] using hp_m.leadingCoeff
    have hsq2n : (polyOf a ^ 2).coeff (2 * n) = 1 := by
      rw [sq, coeff_mul, Finset.sum_eq_single (n, n)]
      · rw [hlead, mul_one]
      · intro ij hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        by_cases h1 : n < ij.1
        · rw [coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ h1), zero_mul]
        · have hne' : ij.1 ≠ n ∨ ij.2 ≠ n := by by_contra hcon; push Not at hcon; exact hne (Prod.ext hcon.1 hcon.2)
          have h2 : n < ij.2 := by omega
          have h0 : (polyOf a).coeff ij.2 = 0 := coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ h2)
          rw [h0, mul_zero]
      · intro h; simp [Finset.HasAntidiagonal.mem_antidiagonal] at h; omega
    rw [quotPolyRec, quotPolyRec, mul_zero, sub_zero, zero_add, Nat.sub_zero,
      show n - 1 + (n + 1) = 2 * n by omega, hsq2n, mul_one]
  have hc_1 : (polyOf a ^ 2 - (polyOf a).derivative * quotPolyRec n a 1).coeff (2 * n - 1) = 0 := by
    rw [h01, coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
    have hp_d := natDegree_polyOf hn a
    have hp_c : (polyOf a).coeff (n - 1) = 0 := coeff_sub_one_polyOf hn a
    have hsq_2n1 : (polyOf a ^ 2).coeff (2 * n - 1) = 0 := by
      rw [sq, coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases h1 : ij.1 = n
      · have h2 : ij.2 = n - 1 := by omega
        rw [h2, hp_c, mul_zero]
      · by_cases h2 : ij.2 = n
        · have h1' : ij.1 = n - 1 := by omega
          rw [h1', hp_c, zero_mul]
        · by_cases hgt1 : n < ij.1
          · rw [coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ hgt1), zero_mul]
          · have hgt2 : n < ij.2 := by omega
            have h0 : (polyOf a).coeff ij.2 = 0 := coeff_eq_zero_of_natDegree_lt (hp_d.symm ▸ hgt2)
            rw [h0, mul_zero]
    have hder_n2 : (polyOf a).derivative.coeff (2 * n - 1 - (n + 1)) = 0 := by
      rw [show 2 * n - 1 - (n + 1) = n - 2 by omega, coeff_derivative,
        show n - 2 + 1 = n - 1 by omega, hp_c, zero_mul]
    have hle_exp : n + 1 ≤ 2 * n - 1 := by omega
    simp [hsq_2n1, hle_exp, hder_n2]
  have h2_eq : quotPolyRec n a 2 = C (n : ℂ)⁻¹ * X ^ (n + 1) := by
    change quotPolyRec n a (1 + 1) = _
    rw [quotPolyRec, show n - 1 + (n + 1 - 1) = 2 * n - 1 by omega, hc_1, mul_zero, C_0, zero_mul, add_zero, h01]
  refine ⟨natDegree_quotPolyRec_le a (n + 2), ?_, ?_⟩
  · rw [hc2 (n + 1) (by omega), h2_eq, coeff_C_mul_X_pow]
    simp
  · rw [hc2 n le_rfl, h2_eq, coeff_C_mul_X_pow]
    simp [show n ≠ n + 1 by omega]

lemma contDiff_quotPolyRec {n : ℕ} (hn : 2 ≤ n) :
    ∀ k r : ℕ, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (quotPolyRec n a k).coeff r) := by
  intro k
  induction k with
  | zero =>
    intro r
    simpa [quotPolyRec] using contDiff_const
  | succ k ih =>
    intro r
    dsimp only [quotPolyRec]
    have hp_cd : ∀ d, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (polyOf a).coeff d) :=
      contDiff_polyOf_coeff hn
    have hsq_cd : ∀ d, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (polyOf a ^ 2).coeff d) := by
      intro d
      simp_rw [sq, coeff_mul]
      exact ContDiff.sum fun ij _ => (hp_cd ij.1).mul (hp_cd ij.2)
    have hder_cd : ∀ d, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (polyOf a).derivative.coeff d) := by
      intro d
      simp_rw [coeff_derivative]
      exact (hp_cd (d + 1)).mul contDiff_const
    have hprod_cd : ∀ d, ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => ((polyOf a).derivative * quotPolyRec n a k).coeff d) := by
      intro d
      simp_rw [coeff_mul]
      exact ContDiff.sum fun ij _ => (hder_cd ij.1).mul (ih ij.2)
    have hc_cd : ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ =>
        (n : ℂ)⁻¹ * ((polyOf a ^ 2 - (polyOf a).derivative * quotPolyRec n a k).coeff (n - 1 + (n + 1 - k)))) := by
      simp_rw [coeff_sub]
      exact contDiff_const.mul ((hsq_cd _).sub (hprod_cd _))
    simp_rw [coeff_add, coeff_C_mul_X_pow]
    refine (ih r).add ?_
    split_ifs
    · exact hc_cd
    · exact contDiff_const

lemma contDiff_quotPoly_coeff {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ContDiff ℂ 2 (fun a : Fin (n - 1) → ℂ => (quotPoly n (polyOf a)).coeff r) := by
  have heq : (fun a : Fin (n - 1) → ℂ => (quotPoly n (polyOf a)).coeff r) =
      fun a => (quotPolyRec n a (n + 2)).coeff r := funext fun a => by rw [(quotPoly_eq_quotPolyRec hn a).1]
  rw [heq]
  exact contDiff_quotPolyRec hn (n + 2) r

lemma contDiff_quotPoly_eval {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℂ 2 (fun p : (Fin (n - 1) → ℂ) × ℂ => (quotPoly n (polyOf p.1)).eval p.2) := by
  have heq : (fun p : (Fin (n - 1) → ℂ) × ℂ => (quotPoly n (polyOf p.1)).eval p.2) =
      fun p => ∑ r ∈ Finset.range (n + 2), (quotPoly n (polyOf p.1)).coeff r * p.2 ^ r := by
    ext ⟨a, z⟩
    rw [eval_eq_sum_range]
    have hdeg := (quotPoly_leading_coeffs hn a).1
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) ?_
    intro r _ hrn
    rw [Finset.mem_range] at hrn
    rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (Nat.not_lt.mp hrn)), zero_mul]
  rw [heq]
  refine ContDiff.sum fun r _ => ?_
  exact ((contDiff_quotPoly_coeff hn r).comp contDiff_fst).mul (contDiff_snd.pow r)

end QuotPolySection

section ClampedRetraction

noncomputable def clampC (R : ℝ) (x : ℂ) : ℂ :=
  if ‖x‖ ≤ R then x else ((R / ‖x‖ : ℝ) : ℂ) * x

lemma norm_clampC_le {R : ℝ} (hR : 0 ≤ R) (x : ℂ) : ‖clampC R x‖ ≤ R := by
  dsimp only [clampC]
  split_ifs with hx
  · exact hx
  · have hx_pos : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge hx)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']

lemma clampC_eq_self {R : ℝ} {x : ℂ} (hx : ‖x‖ ≤ R) : clampC R x = x := by
  simp [clampC, hx]

lemma lipschitzWith_clampC {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 2 (clampC R) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  have h1 : ∀ a b : ℂ, ‖a‖ ≤ R → R < ‖b‖ →
      ‖a - ((R / ‖b‖ : ℝ) : ℂ) * b‖ ≤ 2 * ‖a - b‖ := by
    intro a b ha hb
    have hb_pos : 0 < ‖b‖ := hR.trans_lt hb
    have hdiv : ‖(1 - ((R / ‖b‖ : ℝ) : ℂ)) * b‖ = ‖b‖ - R := by
      have hsub_eq : (1 : ℂ) - ((R / ‖b‖ : ℝ) : ℂ) = (((1 - R / ‖b‖ : ℝ)) : ℂ) := by push_cast; ring
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hb_pos).mpr hb.le))]
      field_simp [hb_pos.ne']
    have hbd_sub : ‖b‖ - R ≤ ‖a - b‖ := by
      have h2 := norm_sub_norm_le b a
      rw [norm_sub_rev] at h2
      linarith
    calc ‖a - ((R / ‖b‖ : ℝ) : ℂ) * b‖
        = ‖(a - b) + (1 - ((R / ‖b‖ : ℝ) : ℂ)) * b‖ := by ring_nf
      _ ≤ ‖a - b‖ + ‖(1 - ((R / ‖b‖ : ℝ) : ℂ)) * b‖ := norm_add_le _ _
      _ = ‖a - b‖ + (‖b‖ - R) := by rw [hdiv]
      _ ≤ ‖a - b‖ + ‖a - b‖ := by linarith [hbd_sub]
      _ = 2 * ‖a - b‖ := by ring
  dsimp only [clampC]
  split_ifs with hx hy hy
  · linarith [norm_nonneg (x - y)]
  · exact h1 x y hx (lt_of_not_ge hy)
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact h1 y x hy (lt_of_not_ge hx)
  · have hx_pos : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge hx)
    have hy_pos : 0 < ‖y‖ := hR.trans_lt (lt_of_not_ge hy)
    have hid : ((R / ‖x‖ : ℝ) : ℂ) * x - ((R / ‖y‖ : ℝ) : ℂ) * y =
        ((R / ‖x‖ : ℝ) : ℂ) * (x - y) + (((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ)) * y := by
      push_cast; ring
    have hnorm1 : ‖((R / ‖x‖ : ℝ) : ℂ) * (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR hx_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hx_pos).mpr (le_of_not_ge hx))
    have hnorm2 : ‖(((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ)) * y‖ ≤ ‖x - y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hd : R / ‖x‖ - R / ‖y‖ = R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
        field_simp [hx_pos.ne', hy_pos.ne']
      rw [hd, abs_div, abs_mul, abs_of_nonneg hR, abs_of_pos (mul_pos hx_pos hy_pos)]
      have htri : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le x y
      calc R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖
          = (R / ‖x‖) * |‖y‖ - ‖x‖| := by field_simp [hx_pos.ne', hy_pos.ne']
        _ ≤ 1 * ‖x - y‖ := mul_le_mul ((div_le_one hx_pos).mpr (le_of_not_ge hx)) htri (abs_nonneg _) zero_le_one
        _ = ‖x - y‖ := one_mul _
    rw [hid]
    calc ‖((R / ‖x‖ : ℝ) : ℂ) * (x - y) + (((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ)) * y‖
        ≤ ‖((R / ‖x‖ : ℝ) : ℂ) * (x - y)‖ + ‖(((R / ‖x‖ - R / ‖y‖ : ℝ) : ℂ)) * y‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add hnorm1 hnorm2
      _ = 2 * ‖x - y‖ := by ring

end ClampedRetraction

section SourceFlowSection

lemma quot_f_eval_lip_w {n : ℕ} (hn : 2 ≤ n) (R_coeff R_q K_q : ℝ) (hRq : 0 ≤ R_q)
    (hK_q : ∀ p ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff ×ˢ closedBall (0 : ℂ) R_q,
      ‖fderiv ℂ (fun q : (Fin (n - 1) → ℂ) × ℂ => (quotPoly n (polyOf q.1)).eval q.2) p‖ ≤ K_q)
    {a₀ : Fin (n - 1) → ℂ} (ha₀ : a₀ ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff) (u v : ℂ) :
    ‖(quotPoly n (polyOf a₀)).eval (clampC R_q u) -
      (quotPoly n (polyOf a₀)).eval (clampC R_q v)‖ ≤ 2 * max K_q 0 * ‖u - v‖ := by
  let f_eval : ((Fin (n - 1) → ℂ) × ℂ) → ℂ := fun p => (quotPoly n (polyOf p.1)).eval p.2
  have hf_cd : ContDiff ℂ 2 f_eval := contDiff_quotPoly_eval hn
  have hderiv : ∀ x ∈ closedBall (0 : ℂ) R_q,
      HasFDerivWithinAt (fun w => f_eval (a₀, w))
        (((fderiv ℂ f_eval (a₀, x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)).restrictScalars ℝ)
        (closedBall 0 R_q) x := by
    intro x _
    have hp : HasFDerivAt (fun w : ℂ => (a₀, w)) (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ) x :=
      (hasFDerivAt_const a₀ x).prodMk (hasFDerivAt_id x)
    exact (((hf_cd.differentiable (by simp)) _).hasFDerivAt.comp x hp |>.restrictScalars ℝ).hasFDerivWithinAt
  have hbd : ∀ x ∈ closedBall (0 : ℂ) R_q,
      ‖((fderiv ℂ f_eval (a₀, x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)).restrictScalars ℝ‖ ≤
        max K_q 0 := by
    intro x hx
    change ‖(fderiv ℂ f_eval (a₀, x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)‖ ≤ _
    calc ‖(fderiv ℂ f_eval (a₀, x)).comp (ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ)‖
        ≤ ‖fderiv ℂ f_eval (a₀, x)‖ * ‖ContinuousLinearMap.inr ℂ (Fin (n - 1) → ℂ) ℂ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℂ f_eval (a₀, x)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
            simpa [Prod.norm_def] using le_max_right (0 : ℝ) ‖z‖
      _ = ‖fderiv ℂ f_eval (a₀, x)‖ := mul_one _
      _ ≤ max K_q 0 := (hK_q _ ⟨ha₀, hx⟩).trans (le_max_left _ _)
  have hmv := (convex_closedBall (0 : ℂ) R_q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbd (mem_closedBall_zero_iff.mpr (norm_clampC_le hRq v))
    (mem_closedBall_zero_iff.mpr (norm_clampC_le hRq u))
  have hc_lip := (lipschitzWith_clampC hRq).dist_le_mul u v
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at hc_lip
  calc ‖f_eval (a₀, clampC R_q u) - f_eval (a₀, clampC R_q v)‖
      ≤ max K_q 0 * ‖clampC R_q u - clampC R_q v‖ := hmv
    _ ≤ max K_q 0 * (2 * ‖u - v‖) := mul_le_mul_of_nonneg_left hc_lip (le_max_right _ _)
    _ = 2 * max K_q 0 * ‖u - v‖ := by ring

lemma src_vf_lipschitz_w {n : ℕ} (hn : 2 ≤ n) (R₀ R_coeff R_q K_q : ℝ) (hR₀ : 0 ≤ R₀) (hRq : 0 ≤ R_q)
    (hK_q : ∀ p ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff ×ˢ closedBall (0 : ℂ) R_q,
      ‖fderiv ℂ (fun q : (Fin (n - 1) → ℂ) × ℂ => (quotPoly n (polyOf q.1)).eval q.2) p‖ ≤ K_q)
    {β₀ : ℂ} (hβ₀ : ‖β₀‖ ≤ R₀) {a₀ : Fin (n - 1) → ℂ} (ha₀ : a₀ ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff) :
    LipschitzOnWith ⟨2 * R₀ * max K_q 0 + 1, by positivity⟩
      (fun w => β₀ * (quotPoly n (polyOf a₀)).eval (clampC R_q w)) univ := by
  refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
  have h1 := quot_f_eval_lip_w hn R_coeff R_q K_q hRq hK_q ha₀ u v
  calc ‖β₀‖ * ‖(quotPoly n (polyOf a₀)).eval (clampC R_q u) - (quotPoly n (polyOf a₀)).eval (clampC R_q v)‖
      ≤ R₀ * (2 * max K_q 0 * ‖u - v‖) := mul_le_mul hβ₀ h1 (norm_nonneg _) hR₀
    _ ≤ (2 * R₀ * max K_q 0 + 1) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]

lemma implicit_hasDerivAt_of_zero_lipschitz {H : ℂ → ℂ → ℂ} {y : ℂ → ℂ}
    {x₀ D_x D_y : ℂ} (hDy : D_y ≠ 0)
    (hH : HasFDerivAt (fun p : ℂ × ℂ => H p.1 p.2)
      (D_x • ContinuousLinearMap.fst ℂ ℂ ℂ + D_y • ContinuousLinearMap.snd ℂ ℂ ℂ) (x₀, y x₀))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hlip : ∀ x ∈ ball x₀ δ, ‖y x - y x₀‖ ≤ C * ‖x - x₀‖)
    (hzero : ∀ x ∈ ball x₀ δ, H x (y x) = 0) :
    HasDerivAt y (-D_x / D_y) x₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := max 1 C
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDy_pos : 0 < ‖D_y‖ := norm_pos_iff.mpr hDy
  have hlo := hH.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  let c' : ℝ := c * ‖D_y‖ / M
  have hc' : 0 < c' := div_pos (mul_pos hc hDy_pos) hM_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hlo hc')
  let r_lim : ℝ := min δ (δ₁ / M)
  have hr_lim_pos : 0 < r_lim := lt_min hδ (div_pos hδ₁_pos hM_pos)
  rw [Metric.eventually_nhds_iff]
  refine ⟨r_lim, hr_lim_pos, fun {h} hh => ?_⟩
  rw [dist_zero_right] at hh
  have hx_mem : x₀ + h ∈ ball x₀ δ := by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left]
    exact hh.trans_le (min_le_left _ _)
  have hy_lip : ‖y (x₀ + h) - y x₀‖ ≤ C * ‖h‖ := by
    simpa [add_sub_cancel_left] using hlip (x₀ + h) hx_mem
  let Δp : ℂ × ℂ := (h, y (x₀ + h) - y x₀)
  have hΔp_norm : ‖Δp‖ ≤ M * ‖h‖ := by
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      (hy_lip.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hΔp_ball : Δp ∈ ball (0 : ℂ × ℂ) δ₁ := by
    rw [mem_ball_zero_iff]
    have hlt : ‖h‖ < δ₁ / M := hh.trans_le (min_le_right _ _)
    have hlt' : M * ‖h‖ < δ₁ := by rw [← lt_div_iff₀' hM_pos]; exact hlt
    exact hΔp_norm.trans_lt hlt'
  have hest := hδ₁ (y := (x₀ + h, y (x₀ + h))) (by
    rw [show dist (x₀ + h, y (x₀ + h)) (x₀, y x₀) = ‖Δp‖ by
      rw [dist_eq_norm]; congr 1; ext <;> simp [Δp]]
    exact (mem_ball_zero_iff.mp hΔp_ball))
  have hpair_add : (x₀ + h, y (x₀ + h)) - (x₀, y x₀) = Δp := by ext <;> simp [Δp]
  rw [hpair_add] at hest
  have h0_1 : H (x₀ + h) (y (x₀ + h)) = 0 := hzero (x₀ + h) hx_mem
  have h0_2 : H x₀ (y x₀) = 0 := hzero x₀ (mem_ball_self hδ)
  rw [h0_1, h0_2, sub_self, zero_sub, norm_neg] at hest
  have hL : (D_x • ContinuousLinearMap.fst ℂ ℂ ℂ + D_y • ContinuousLinearMap.snd ℂ ℂ ℂ) Δp =
      D_x * h + D_y * (y (x₀ + h) - y x₀) := by
    simp [Δp, smul_eq_mul]
  rw [hL] at hest
  have hid : D_y * (y (x₀ + h) - y x₀ - h • (-D_x / D_y)) =
      D_x * h + D_y * (y (x₀ + h) - y x₀) := by
    rw [smul_eq_mul]
    field_simp [hDy]
    ring
  have hmul_le : ‖D_y‖ * ‖y (x₀ + h) - y x₀ - h • (-D_x / D_y)‖ ≤ (c * ‖D_y‖) * ‖h‖ := by
    rw [← norm_mul, hid]
    calc ‖D_x * h + D_y * (y (x₀ + h) - y x₀)‖
        ≤ c' * ‖Δp‖ := hest
      _ ≤ c' * (M * ‖h‖) := mul_le_mul_of_nonneg_left hΔp_norm hc'.le
      _ = (c * ‖D_y‖) * ‖h‖ := by dsimp only [c']; field_simp [hM_pos.ne']
  have hdiv := (mul_le_mul_iff_of_pos_left hDy_pos).mp (by
    calc ‖D_y‖ * ‖y (x₀ + h) - y x₀ - h • (-D_x / D_y)‖
        ≤ ‖D_y‖ * (c * ‖h‖) := by linarith)
  simpa [add_sub_cancel_left] using hdiv

lemma src_ode_exists_global {n : ℕ} (hn : 2 ≤ n) (R₀ R_coeff R_w : ℝ)
    (hR₀_pos : 0 < R₀) (hRw_pos : 0 ≤ R_w) (a : ℂ → Fin (n - 1) → ℂ)
    (ha_cont : ContinuousOn a (closedBall 0 R₀)) (ha_bd : ∀ β ∈ closedBall (0 : ℂ) R₀, ‖a β‖ ≤ R_coeff) :
    ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z : ℂ, ∃ w : ℝ → ℂ, w 0 = z ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w
        (β * (quotPoly n (polyOf (a ((s : ℂ) * β)))).eval (clampC (R_w + 1) (w s))) (Icc 0 1) s := by
  let R_q : ℝ := R_w + 1; have hRq_pos : 0 < R_q := by positivity
  let K_box : Set ((Fin (n - 1) → ℂ) × ℂ) := closedBall 0 R_coeff ×ˢ closedBall 0 R_q
  let f_eval : ((Fin (n - 1) → ℂ) × ℂ) → ℂ := fun p => (quotPoly n (polyOf p.1)).eval p.2
  have hf_cd : ContDiff ℂ 2 f_eval := contDiff_quotPoly_eval hn
  have hK_cpt : IsCompact K_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M_q, hM_q⟩ := hK_cpt.exists_bound_of_continuousOn hf_cd.continuous.continuousOn
  obtain ⟨K_q, hK_q⟩ := hK_cpt.exists_bound_of_continuousOn (hf_cd.continuous_fderiv (by simp)).continuousOn
  intro β hβ z; have hβ_n : ‖β‖ ≤ R₀ := mem_closedBall_zero_iff.mp hβ
  have hsβ_mem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s : ℂ) * β ∈ closedBall 0 R₀ := fun hs => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hβ_n
  let vf : ℝ → ℂ → ℂ := fun s w => β * f_eval (a ((s : ℂ) * β), clampC R_q w)
  let L_vf : ℝ≥0 := ⟨2 * R₀ * max K_q 0 + 1, by positivity⟩
  let M_vf : ℝ≥0 := ⟨R₀ * max M_q 0 + 1, by positivity⟩
  let N : ℕ := Nat.ceil (M_vf : ℝ) + 1; have hN_pos : 0 < N := by positivity
  have hN_ge : (M_vf : ℝ) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hstep : ∀ k : ℕ, k ≤ N → ∃ w : ℝ → ℂ, w 0 = z ∧ ∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), HasDerivWithinAt w (vf s (w s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s := by
    intro k hkN; induction k with
    | zero => refine ⟨fun _ => z, rfl, fun s hs => by simp only [Nat.cast_zero, zero_div] at hs ⊢; obtain rfl := le_antisymm hs.2 hs.1; exact hasDerivWithinAt_singleton_any _ _ 0⟩
    | succ k ih =>
      obtain ⟨w_prev, hw0, hw_ode⟩ := ih (Nat.le_of_succ_le hkN)
      let tmin : ℝ := (k : ℝ) / (N : ℝ); let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have ht0_mem : (0 : ℝ) ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have htmax_le1 : tmax ≤ 1 := by dsimp [tmax]; rw [div_le_one (by positivity)]; exact_mod_cast hkN
      let t₀ : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
      have ha_s : ContinuousOn (fun s : ℝ => a ((s : ℂ) * β)) (Icc 0 1) :=
        ha_cont.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn fun _ hs => hsβ_mem hs
      have hPL : IsPicardLindelof vf t₀ (w_prev tmin) 1 0 M_vf L_vf := {
        lipschitzOnWith := fun s hs => (src_vf_lipschitz_w hn R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le hK_q hβ_n
          (mem_closedBall_zero_iff.mpr (ha_bd _ (hsβ_mem ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩)))).mono (subset_univ _)
        continuousOn := fun x _ => continuousOn_const.mul (hf_cd.continuous.continuousOn.comp
          ((ha_s.mono fun s hs => ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩).prodMk continuousOn_const) (mapsTo_univ _ _))
        norm_le := fun s hs x _ => by
          dsimp [vf]; rw [norm_mul]
          have hbox : (a ((s : ℂ) * β), clampC R_q x) ∈ K_box := ⟨mem_closedBall_zero_iff.mpr (ha_bd _ (hsβ_mem ⟨le_trans ht0_mem hs.1, hs.2.trans htmax_le1⟩)),
            mem_closedBall_zero_iff.mpr (norm_clampC_le hRq_pos.le x)⟩
          exact (mul_le_mul hβ_n ((hM_q _ hbox).trans (le_max_left _ _)) (norm_nonneg _) hR₀_pos.le).trans
            (by change R₀ * max M_q 0 ≤ R₀ * max M_q 0 + 1; linarith)
        mul_max_le := by
          have hsub : max (tmax - t₀) (t₀ - tmin) = 1 / (N : ℝ) := by
            dsimp [t₀, tmin, tmax]; rw [show ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) by push_cast; ring, sub_self, max_eq_left (by positivity)]
          rw [hsub]; calc (M_vf : ℝ) * (1 / (N : ℝ)) = (M_vf : ℝ) / (N : ℝ) := by ring
            _ ≤ 1 := (div_le_one (by exact_mod_cast hN_pos)).mpr hN_ge
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by norm_num }
      obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      exact ⟨fun s => if s ≤ tmin then w_prev s else α s, by dsimp; rw [if_pos ht0_mem, hw0], hasDerivWithinAt_patch ht0_mem ht_le hα0.symm hw_ode hα_ode⟩
  obtain ⟨w, hw0, hw_ode⟩ := hstep N le_rfl
  rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne')] at hw_ode; exact ⟨w, hw0, hw_ode⟩

lemma src_ode_unique_sub {n : ℕ} (hn : 2 ≤ n) (R₀ R_coeff R_w : ℝ)
    (hR₀_pos : 0 < R₀) (hRw_pos : 0 ≤ R_w) (a : ℂ → Fin (n - 1) → ℂ)
    (ha_bd : ∀ β ∈ closedBall (0 : ℂ) R₀, ‖a β‖ ≤ R_coeff)
    {β : ℂ} (hβ : β ∈ closedBall 0 R₀) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {w₁ w₂ : ℝ → ℂ} (h0 : w₁ 0 = w₂ 0)
    (h1 : ∀ s ∈ Icc 0 b, HasDerivWithinAt w₁ (β * (quotPoly n (polyOf (a ((s : ℂ) * β)))).eval (clampC (R_w + 1) (w₁ s))) (Icc 0 b) s)
    (h2 : ∀ s ∈ Icc 0 b, HasDerivWithinAt w₂ (β * (quotPoly n (polyOf (a ((s : ℂ) * β)))).eval (clampC (R_w + 1) (w₂ s))) (Icc 0 b) s) :
    ∀ s ∈ Icc 0 b, w₁ s = w₂ s := by
  let R_q : ℝ := R_w + 1; have hRq_pos : 0 < R_q := by positivity
  let f_eval : ((Fin (n - 1) → ℂ) × ℂ) → ℂ := fun p => (quotPoly n (polyOf p.1)).eval p.2
  obtain ⟨K_q, hK_q⟩ := ((isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).prod (isCompact_closedBall (0 : ℂ) R_q)).exists_bound_of_continuousOn
    ((contDiff_quotPoly_eval hn).continuous_fderiv (by simp)).continuousOn
  have hβ_n : ‖β‖ ≤ R₀ := mem_closedBall_zero_iff.mp hβ
  let vf : ℝ → ℂ → ℂ := fun s w => β * f_eval (a ((s : ℂ) * β), clampC R_q w)
  let L_vf : ℝ≥0 := ⟨2 * R₀ * max K_q 0 + 1, by positivity⟩
  have hK_lip : ∀ t ∈ Ico (0 : ℝ) b, LipschitzOnWith L_vf (vf t) univ := fun t ht =>
    src_vf_lipschitz_w hn R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le hK_q hβ_n (mem_closedBall_zero_iff.mpr (ha_bd _ (by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2.le.trans hb1)).trans hβ_n)))
  have hIco_nhds : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) b → Icc 0 b ∈ 𝓝[Ici t] t := fun ht =>
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun u ⟨hu1, hu2⟩ => ⟨le_trans ht.1 hu2, le_of_lt hu1⟩⟩
  have hdist := dist_le_of_approx_trajectories_ODE_of_mem hK_lip
    (fun s hs => (h1 s hs).continuousWithinAt) (fun t ht => (h1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
    (fun _ _ => by rw [dist_self]) (fun _ _ => trivial)
    (fun s hs => (h2 s hs).continuousWithinAt) (fun t ht => (h2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
    (fun _ _ => by rw [dist_self]) (fun _ _ => trivial) (by rw [h0, dist_self])
  intro s hs; have hle := hdist s hs; simp only [gronwallBound, zero_add, zero_div, zero_mul, ite_self, dist_eq_norm] at hle
  exact eq_of_sub_eq_zero (norm_le_zero_iff.mp hle)

lemma norm_polyOf_ge_of_norm_ge {n : ℕ} (hn : 2 ≤ n) (R_coeff M_bd : ℝ) (hR_nn : 0 ≤ R_coeff) (hM_nn : 0 ≤ M_bd) :
    let R_w : ℝ := max 2 (2 * ((n : ℝ) * R_coeff + M_bd + 2))
    ∀ a : Fin (n - 1) → ℂ, ‖a‖ ≤ R_coeff → ∀ w : ℂ, ‖(polyOf a).eval w‖ ≤ M_bd → ‖w‖ ≤ R_w := by
  intro R_w a ha w hw; by_contra! hgt
  have hw1 : 1 ≤ ‖w‖ := by linarith [le_max_left (2 : ℝ) (2 * ((n : ℝ) * R_coeff + M_bd + 2))]
  have hS_le : ∑ k ∈ Finset.range n, ‖(polyOf a).coeff k‖ ≤ (n : ℝ) * R_coeff :=
    calc ∑ k ∈ Finset.range n, ‖(polyOf a).coeff k‖
        ≤ ∑ _k ∈ Finset.range n, R_coeff := Finset.sum_le_sum fun k hk => by
          rw [Finset.mem_range] at hk
          by_cases hk1 : k = n - 1
          · rw [hk1, coeff_sub_one_polyOf hn a, norm_zero]; exact hR_nn
          · have hc : (polyOf a).coeff k = a ⟨k, by omega⟩ := by
              rw [coeff_polyOf hn, if_neg (by omega), dif_pos (by omega)]
            rw [hc]; exact (norm_le_pi_norm a ⟨k, by omega⟩).trans ha
      _ = (n : ℝ) * R_coeff := by simp [Finset.sum_const, nsmul_eq_mul]
  have hRw_pos : 0 < R_w := by linarith [le_max_left (2 : ℝ) (2 * ((n : ℝ) * R_coeff + M_bd + 2))]
  have hsub_lt : ‖(polyOf a).eval w / w ^ n - 1‖ < 1 / 2 := (monic_eval_div_pow_sub_one_le (by omega : 1 ≤ n) (monic_polyOf hn a) (natDegree_polyOf hn a) hw1).trans_lt (by
    calc (∑ k ∈ Finset.range n, ‖(polyOf a).coeff k‖) / ‖w‖ ≤ (n : ℝ) * R_coeff / R_w := by gcongr
      _ < 1 / 2 := by rw [div_lt_div_iff₀ hRw_pos zero_lt_two]; nlinarith [le_max_right (2 : ℝ) (2 * ((n : ℝ) * R_coeff + M_bd + 2))])
  have hnorm_ge : 1 / 2 < ‖(polyOf a).eval w / w ^ n‖ := by have := norm_sub_norm_le 1 ((polyOf a).eval w / w ^ n); rw [norm_one, norm_sub_rev] at this; linarith
  have hwn_ge : R_w ≤ ‖w‖ ^ n := hgt.le.trans ((pow_one _).symm.le.trans (pow_le_pow_right₀ hw1 (by omega)))
  rw [norm_div, norm_pow, lt_div_iff₀ (pow_pos (by linarith) n)] at hnorm_ge
  nlinarith [le_max_right (2 : ℝ) (2 * ((n : ℝ) * R_coeff + M_bd + 2)), show (0 : ℝ) ≤ (n : ℝ) * R_coeff by positivity]

private lemma hasFDerivAt_polyOf_eval_gen {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → Fin (n - 1) → ℂ) (v : E → ℂ) (x₀ : E) (du : Fin (n - 1) → E →L[ℂ] ℂ) (dv : E →L[ℂ] ℂ)
    (hu : ∀ k, HasFDerivAt (fun x => u x k) (du k) x₀) (hv : HasFDerivAt v dv x₀) :
    HasFDerivAt (fun x : E => (polyOf (u x)).eval (v x))
      ((∑ k : Fin (n - 1), (v x₀ ^ (k : ℕ)) • du k) +
        ((polyOf (u x₀)).derivative.eval (v x₀)) • dv) x₀ := by
  have heq : (fun x : E => (polyOf (u x)).eval (v x)) = fun x => v x ^ n + ∑ k : Fin (n - 1), u x k * v x ^ (k : ℕ) := by
    ext x; simp [polyOf, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  have h1 : HasFDerivAt (fun x : E => v x ^ n) (((n : ℂ) * v x₀ ^ (n - 1)) • dv) x₀ :=
    by simpa only [nsmul_eq_mul] using hv.pow n
  have h2 : ∀ k : Fin (n - 1), HasFDerivAt (fun x : E => u x k * v x ^ (k : ℕ))
      ((v x₀ ^ (k : ℕ)) • du k + (u x₀ k * (((k : ℕ) : ℂ) * v x₀ ^ ((k : ℕ) - 1))) • dv) x₀ := fun k => by
    have hk := (hu k).mul (hv.pow (k : ℕ))
    refine hk.congr_fderiv ?_; ext dx; simp [smul_eq_mul]; ring
  rw [heq]; refine (h1.add (HasFDerivAt.fun_sum fun k _ => h2 k)).congr_fderiv ?_; ext dx
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hdv : (polyOf (u x₀)).derivative.eval (v x₀) =
      (n : ℂ) * v x₀ ^ (n - 1) + ∑ k : Fin (n - 1), u x₀ k * (((k : ℕ) : ℂ) * v x₀ ^ ((k : ℕ) - 1)) := by
    simp only [polyOf, derivative_add, derivative_X_pow, derivative_sum, derivative_C_mul_X_pow,
      eval_add, eval_mul, eval_C, eval_natCast, eval_X_pow, eval_finsetSum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  rw [hdv, add_mul, Finset.sum_mul, Finset.sum_add_distrib]; ring

lemma src_ode_bootstrap {n : ℕ} (hn : 2 ≤ n) (Q : ℂ[X])
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0)
    (R₀ R_coeff s : ℝ) (hR₀_pos : 0 < R₀) (hR₀_lt1 : R₀ < 1) (hs_gt1 : 1 < s) (hRs : R₀ * s < 1)
    (a : ℂ → Fin (n - 1) → ℂ) (ha0 : a 0 = coeffsOf n Q)
    (ha_bd : ∀ β ∈ closedBall (0 : ℂ) R₀, ‖a β‖ ≤ R_coeff)
    (ha_ray : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => a ((u : ℂ) * β)) (β • remCoeffs (a ((t : ℂ) * β))) (Icc 0 1) t) :
    let M_bd : ℝ := s / (1 - R₀ * s)
    let R_w : ℝ := max 2 (2 * ((n : ℝ) * R_coeff + M_bd + 2))
    ∀ {β : ℂ}, β ∈ closedBall 0 R₀ → ∀ {z : ℂ}, ‖Q.eval z‖ < s →
      ∀ {w : ℝ → ℂ}, w 0 = z →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w
          (β * (quotPoly n (polyOf (a ((t : ℂ) * β)))).eval (clampC (R_w + 1) (w t))) (Icc 0 1) t) →
        (∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ R_w ∧
          (polyOf (a ((t : ℂ) * β))).eval (w t) = Q.eval z / (1 - (t : ℂ) * β * Q.eval z)) := by
  intro M_bd R_w β hβ z hz w hw0 hw_ode
  have hβ_n : ‖β‖ ≤ R₀ := mem_closedBall_zero_iff.mp hβ
  have hR_coeff_nn : 0 ≤ R_coeff := (norm_nonneg _).trans (ha_bd β hβ)
  have hM_bd_nn : 0 ≤ M_bd := div_nonneg (by positivity) (by linarith)
  have hRw_ge2 : 2 ≤ R_w := le_max_left _ _
  have htβ : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t : ℂ) * β ∈ closedBall 0 R₀ := fun {t} ht => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hβ_n
  have hprod_t : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ) * β * Q.eval z‖ ≤ R₀ * s := fun {t} ht => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖β‖ * ‖Q.eval z‖ ≤ 1 * R₀ * s := by gcongr; exact ht.2
      _ = R₀ * s := by ring
  have hm_den_ne : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (t : ℂ) * β * Q.eval z ≠ 0 := fun t ht h0 => by
    have hn1 : ‖(1 : ℂ)‖ ≤ R₀ * s := (sub_eq_zero.mp h0) ▸ hprod_t ht
    rw [norm_one] at hn1; linarith
  let m : ℝ → ℂ := fun t => Q.eval z / (1 - (t : ℂ) * β * Q.eval z)
  have hm_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖m t‖ ≤ M_bd := fun t ht => by
    have hden_lo : 1 - R₀ * s ≤ ‖1 - (t : ℂ) * β * Q.eval z‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * β * Q.eval z); rw [norm_one] at hsub; linarith [hprod_t ht]
    dsimp only [m, M_bd]; rw [norm_div]; exact div_le_div₀ (by positivity : (0 : ℝ) ≤ s) hz.le (by linarith) hden_lo
  have hm_ode : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt m (β * (m t) ^ 2) (Icc 0 1) t := fun t ht => by
    have hden := hm_den_ne t ht
    have hlin : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * β * Q.eval z) (-β * Q.eval z) t :=
      (((Complex.ofRealCLM.hasDerivAt.mul_const β).mul_const (Q.eval z)).const_sub 1).congr_deriv (by simp)
    exact ((hasDerivAt_const t (Q.eval z)).div hlin hden).hasDerivWithinAt.congr_deriv (by dsimp [m]; field_simp [hden]; ring)
  have hagree_on_Icc : ∀ T ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 T, ‖w t‖ ≤ R_w + 1) →
      ∀ t ∈ Icc 0 T, (polyOf (a ((t : ℂ) * β))).eval (w t) = m t := by
    intro T hT hw_ball
    let u : ℝ → ℂ := fun t => (polyOf (a ((t : ℂ) * β))).eval (w t)
    have hu0 : u 0 = m 0 := by
      dsimp only [u, m]; rw [Complex.ofReal_zero, zero_mul, ha0, polyOf_coeffsOf hn hQm hQd hQc, hw0]; simp
    have hu_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (β * (u t) ^ 2) (Icc 0 T) t := fun t ht => by
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
      have hsub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans hT.2⟩
      have hw_t := (hw_ode t ht01).mono hsub
      rw [clampC_eq_self (hw_ball t ht)] at hw_t
      have hG_fd := hasFDerivAt_polyOf_eval_gen Prod.fst Prod.snd (a ((t : ℂ) * β), w t)
        (fun k => (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (Fin (n - 1) → ℂ) ℂ))
        (ContinuousLinearMap.snd ℂ (Fin (n - 1) → ℂ) ℂ)
        (fun k => ((ContinuousLinearMap.proj (R := ℂ) k).comp (ContinuousLinearMap.fst ℂ (Fin (n - 1) → ℂ) ℂ)).hasFDerivAt)
        (hasFDerivAt_snd (𝕜 := ℂ))
      have hcomp := (hG_fd.restrictScalars ℝ).comp_hasDerivWithinAt t
        (((ha_ray β hβ t ht01).mono hsub).prodMk hw_t)
      refine hcomp.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply]
      obtain ⟨_, hq_id, hrem_eq⟩ := quotPoly_eq_quotPolyRec hn (a ((t : ℂ) * β))
      have hrem_sum : ∑ k : Fin (n - 1), w t ^ (k : ℕ) * (β * remCoeffs (a ((t : ℂ) * β)) k) =
          β * ((polyOf (a ((t : ℂ) * β)) ^ 2 %ₘ monicDeriv n (polyOf (a ((t : ℂ) * β)))).eval (w t)) := by
        rw [hrem_eq (w t), Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have hev_id := congrArg (fun p : ℂ[X] => p.eval (w t)) hq_id
      simp only [eval_pow, eval_add, eval_mul] at hev_id
      rw [hrem_sum, show (polyOf (a ((t : ℂ) * β))).derivative.eval (w t) * (β * (quotPoly n (polyOf (a ((t : ℂ) * β)))).eval (w t)) =
          β * ((polyOf (a ((t : ℂ) * β))).derivative.eval (w t) * (quotPoly n (polyOf (a ((t : ℂ) * β)))).eval (w t)) by ring,
        ← mul_add, add_comm ((polyOf (a ((t : ℂ) * β)) ^ 2 %ₘ _).eval _), ← hev_id]
    have hm_t_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt m (β * (m t) ^ 2) (Icc 0 T) t :=
      fun t ht => (hm_ode t ⟨ht.1, ht.2.trans hT.2⟩).mono (fun x hx => ⟨hx.1, hx.2.trans hT.2⟩)
    obtain ⟨B_u, hB_u⟩ := isCompact_Icc.exists_bound_of_continuousOn fun t ht => (hu_ode t ht).continuousWithinAt
    let B : ℝ := max (max B_u M_bd) 1; let K_sq : ℝ≥0 := ⟨2 * R₀ * B + 1, by positivity⟩
    have hK_lip : ∀ t ∈ Ico 0 T, LipschitzOnWith K_sq (fun x : ℂ => β * x ^ 2) (closedBall 0 B) := fun t _ =>
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
        have hsq : ‖x ^ 2 - y ^ 2‖ ≤ (2 * B) * ‖x - y‖ := by
          rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, norm_mul]
          exact mul_le_mul_of_nonneg_right ((norm_add_le x y).trans (by linarith [mem_closedBall_zero_iff.mp hx, mem_closedBall_zero_iff.mp hy])) (norm_nonneg _)
        calc ‖β‖ * ‖x ^ 2 - y ^ 2‖
            ≤ R₀ * (2 * B * ‖x - y‖) := mul_le_mul hβ_n hsq (norm_nonneg _) hR₀_pos.le
          _ = (2 * R₀ * B) * ‖x - y‖ := by ring
          _ ≤ (K_sq : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right (by change 2 * R₀ * B ≤ 2 * R₀ * B + 1; linarith) (norm_nonneg _)
    have hIci_sub : ∀ {t : ℝ}, t ∈ Ico 0 T → Icc 0 T ∈ 𝓝[Ici t] t := fun {t} ht =>
      mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun x hx => ⟨le_trans ht.1 hx.2, le_of_lt hx.1⟩⟩
    have hdist := dist_le_of_approx_trajectories_ODE_of_mem (εf := 0) (εg := 0) hK_lip
      (fun t ht => (hu_ode t ht).continuousWithinAt)
      (fun t ht => (hu_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIci_sub ht))
      (fun _ _ => (dist_self _).le)
      (fun t ht => mem_closedBall_zero_iff.mpr ((hB_u t (Ico_subset_Icc_self ht)).trans ((le_max_left _ _).trans (le_max_left _ _))))
      (fun t ht => (hm_t_ode t ht).continuousWithinAt)
      (fun t ht => (hm_t_ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIci_sub ht))
      (fun _ _ => (dist_self _).le)
      (fun t ht => mem_closedBall_zero_iff.mpr ((hm_bd t ⟨ht.1, (Ico_subset_Icc_self ht).2.trans hT.2⟩).trans ((le_max_right _ _).trans (le_max_left _ _))))
      (by rw [hu0, dist_self])
    intro t ht; have hle := hdist t ht; simp only [gronwallBound, zero_add, zero_div, zero_mul, ite_self, dist_eq_norm] at hle
    exact eq_of_sub_eq_zero (norm_le_zero_iff.mp hle)
  have hz_norm : ‖z‖ ≤ R_w := by
    have hz_mbd : ‖Q.eval z‖ ≤ M_bd := hz.le.trans (by
      simpa using div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ s) (by linarith) (by nlinarith : 1 - R₀ * s ≤ 1))
    rw [← polyOf_coeffsOf hn hQm hQd hQc] at hz_mbd
    exact norm_polyOf_ge_of_norm_ge hn R_coeff M_bd hR_coeff_nn hM_bd_nn (a 0)
      (ha_bd 0 (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hR₀_pos.le))) z (by simpa [ha0] using hz_mbd)
  let S_set : Set ℝ := {T ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc 0 T, ‖w t‖ ≤ R_w + 1}
  have hS0 : (0 : ℝ) ∈ S_set := ⟨left_mem_Icc.mpr zero_le_one, fun t ht => by
    have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; rw [hw0]; linarith⟩
  have hS_bdd : BddAbove S_set := ⟨1, fun _ h => h.1.2⟩
  let T₀ : ℝ := sSup S_set
  have hT₀_mem_Icc : T₀ ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hS_bdd hS0, csSup_le ⟨0, hS0⟩ fun _ h => h.1.2⟩
  have hw_cont : ContinuousOn w (Icc 0 1) := fun t ht => (hw_ode t ht).continuousWithinAt
  have hT₀_ball : ∀ t ∈ Icc 0 T₀, ‖w t‖ ≤ R_w + 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · by_cases h0 : T₀ = 0
      · rw [h0, hw0]; linarith
      · have hpos : 0 < T₀ := lt_of_le_of_ne hT₀_mem_Icc.1 (Ne.symm h0)
        choose T_k hTk_mem hTk_gt using fun k : ℕ =>
          exists_lt_of_lt_csSup ⟨0, hS0⟩ (sub_lt_self T₀ (one_div_pos.mpr (by positivity : (0 : ℝ) < (k + 1 : ℕ))))
        have hu_lim : Tendsto T_k atTop (𝓝 T₀) := tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero, one_div, Nat.cast_add, Nat.cast_one] using
            (tendsto_const_nhds (x := T₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
          tendsto_const_nhds (fun k => (hTk_gt k).le) (fun k => le_csSup hS_bdd (hTk_mem k))
        have hlim_w : Tendsto (fun k => ‖w (T_k k)‖) atTop (𝓝 ‖w T₀‖) :=
          ((continuous_norm.continuousAt.comp_continuousWithinAt (hw_cont T₀ hT₀_mem_Icc)).tendsto).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
              (Eventually.of_forall fun k => ⟨(hTk_mem k).1.1, (le_csSup hS_bdd (hTk_mem k)).trans hT₀_mem_Icc.2⟩))
        exact le_of_tendsto hlim_w (Eventually.of_forall fun k => (hTk_mem k).2 (T_k k) ⟨(hTk_mem k).1.1, le_rfl⟩)
    · obtain ⟨T, hT_mem, hT_gt⟩ := exists_lt_of_lt_csSup ⟨0, hS0⟩ ht_lt
      exact hT_mem.2 t ⟨ht.1, hT_gt.le⟩
  have hT₀_strict : ‖w T₀‖ ≤ R_w := by
    have heq := hagree_on_Icc T₀ hT₀_mem_Icc hT₀_ball T₀ ⟨hT₀_mem_Icc.1, le_rfl⟩
    have hm_le := hm_bd T₀ hT₀_mem_Icc; rw [← heq] at hm_le
    exact norm_polyOf_ge_of_norm_ge hn R_coeff M_bd hR_coeff_nn hM_bd_nn (a ((T₀ : ℂ) * β))
      (ha_bd _ (htβ hT₀_mem_Icc)) (w T₀) hm_le
  have hT₀_eq1 : T₀ = 1 := by
    by_contra hne
    have hlt1 : T₀ < 1 := lt_of_le_of_ne hT₀_mem_Icc.2 hne
    have hball_nhds := (Metric.continuousWithinAt_iff.mp (hw_cont T₀ hT₀_mem_Icc)) (1 : ℝ) zero_lt_one
    obtain ⟨δ, hδ_pos, hδ⟩ := hball_nhds
    let T₁ : ℝ := min 1 (T₀ + δ / 2)
    have hT₁_mem : T₁ ∈ S_set := ⟨⟨hT₀_mem_Icc.1.trans (lt_min hlt1 (by linarith)).le, min_le_left _ _⟩, fun t ht => by
      by_cases ht_le : t ≤ T₀
      · exact hT₀_ball t ⟨ht.1, ht_le⟩
      · have hwt := hδ ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht.2.trans (min_le_right _ _)])
        rw [Complex.dist_eq] at hwt
        calc ‖w t‖ = ‖(w t - w T₀) + w T₀‖ := by ring_nf
          _ ≤ ‖w t - w T₀‖ + ‖w T₀‖ := norm_add_le _ _
          _ ≤ R_w + 1 := by linarith [hwt.le, hT₀_strict]⟩
    have := le_csSup hS_bdd hT₁_mem; dsimp [T₁] at this; linarith [lt_min hlt1 (by linarith : T₀ < T₀ + δ / 2)]
  rw [hT₀_eq1] at hT₀_ball
  have heq_all := hagree_on_Icc 1 (right_mem_Icc.mpr zero_le_one) hT₀_ball
  intro t ht
  exact ⟨norm_polyOf_ge_of_norm_ge hn R_coeff M_bd hR_coeff_nn hM_bd_nn (a ((t : ℂ) * β))
    (ha_bd _ (htβ ht)) (w t) ((heq_all t ht).symm ▸ hm_bd t ht), heq_all t ht⟩

lemma injOn_src_flow {n : ℕ} (hn : 2 ≤ n) (R₀ R_coeff R_w : ℝ)
    (hR₀_pos : 0 < R₀) (hRw_pos : 0 ≤ R_w)
    (a : ℂ → Fin (n - 1) → ℂ)
    (ha_bd : ∀ β ∈ closedBall (0 : ℂ) R₀, ‖a β‖ ≤ R_coeff)
    {β : ℂ} (hβ : β ∈ closedBall 0 R₀)
    {w₁ w₂ : ℝ → ℂ}
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w₁
      (β * (quotPoly n (polyOf (a ((s : ℂ) * β)))).eval (clampC (R_w + 1) (w₁ s))) (Icc 0 1) s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w₂
      (β * (quotPoly n (polyOf (a ((s : ℂ) * β)))).eval (clampC (R_w + 1) (w₂ s))) (Icc 0 1) s)
    (h1_eq : w₁ 1 = w₂ 1) :
    w₁ 0 = w₂ 0 := by
  let R_q : ℝ := R_w + 1
  have hRq_pos : 0 < R_q := by positivity
  let K_box : Set ((Fin (n - 1) → ℂ) × ℂ) := closedBall 0 R_coeff ×ˢ closedBall 0 R_q
  let f_eval : ((Fin (n - 1) → ℂ) × ℂ) → ℂ := fun p => (quotPoly n (polyOf p.1)).eval p.2
  have hf_cd : ContDiff ℂ 2 f_eval := contDiff_quotPoly_eval hn
  have hK_cpt : IsCompact K_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K_q, hK_q⟩ := hK_cpt.exists_bound_of_continuousOn
    (hf_cd.continuous_fderiv (by simp)).continuousOn
  have hβ_n : ‖β‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hβ
  let vf : ℝ → ℂ → ℂ := fun t w => -β * f_eval (a (((1 - t : ℝ) : ℂ) * β), clampC R_q w)
  let L_vf : ℝ≥0 := ⟨2 * R₀ * max K_q 0 + 1, by positivity⟩
  have hK_lip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith L_vf (vf t) univ := fun t ht => by
    have ht01 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1⟩
    have htβ : ((1 - t : ℝ) : ℂ) * β ∈ closedBall 0 R₀ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht01.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht01.2).trans hβ_n
    exact src_vf_lipschitz_w hn R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le hK_q (by simpa [norm_neg] using hβ_n)
      (mem_closedBall_zero_iff.mpr (ha_bd _ htβ))
  let v₁ : ℝ → ℂ := fun t => w₁ (1 - t)
  let v₂ : ℝ → ℂ := fun t => w₂ (1 - t)
  have hback : ∀ w : ℝ → ℂ,
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w
        (β * (quotPoly n (polyOf (a ((s : ℂ) * β)))).eval (clampC R_q (w s))) (Icc 0 1) s) →
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => w (1 - u)) (vf t (w (1 - t))) (Icc 0 1) t := by
    intro w hw t ht
    have ht1 : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hlin : HasDerivWithinAt (fun u : ℝ => 1 - u) (-1) (Icc 0 1) t :=
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt.congr_deriv (by ring)
    have hcomp := (hw (1 - t) ht1).scomp t hlin (fun u hu => ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩)
    refine hcomp.congr_deriv ?_
    simp only [vf, f_eval, neg_smul, one_smul]
    ring
  have hv1 := hback w₁ h1
  have hv2 := hback w₂ h2
  have hc1 : ContinuousOn v₁ (Icc 0 1) := fun t ht => (hv1 t ht).continuousWithinAt
  have hc2 : ContinuousOn v₂ (Icc 0 1) := fun t ht => (hv2 t ht).continuousWithinAt
  have hd1 : ∀ t ∈ Ico 0 1, HasDerivWithinAt v₁ (vf t (v₁ t)) (Ici t) t := fun t ht =>
    (hv1 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun u hu => ⟨le_trans ht.1 hu.2, le_of_lt hu.1⟩⟩)
  have hd2 : ∀ t ∈ Ico 0 1, HasDerivWithinAt v₂ (vf t (v₂ t)) (Ici t) t := fun t ht =>
    (hv2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun u hu => ⟨le_trans ht.1 hu.2, le_of_lt hu.1⟩⟩)
  have hdist := dist_le_of_approx_trajectories_ODE_of_mem hK_lip
    hc1 hd1 (fun _ _ => by dsimp only [v₁]; rw [dist_self]) (fun _ _ => trivial)
    hc2 hd2 (fun _ _ => by dsimp only [v₂]; rw [dist_self]) (fun _ _ => trivial)
    (by dsimp only [v₁, v₂]; rw [sub_zero, h1_eq, dist_self])
  have h1_le := hdist 1 (right_mem_Icc.mpr zero_le_one)
  simp only [gronwallBound, zero_add, zero_div, zero_mul, ite_self, dist_eq_norm] at h1_le
  have hv_eq : v₁ 1 = v₂ 1 := eq_of_sub_eq_zero (norm_le_zero_iff.mp h1_le)
  simpa [v₁, v₂] using hv_eq

end SourceFlowSection

section TaylorAndParsevalSection

lemma iteratedDeriv_zero_eq_of_hasSum_ball {f : ℂ → ℂ} {c_seq : ℕ → ℂ} {R : ℝ}
    (hR : 0 < R) (hsum : ∀ β ∈ ball (0 : ℂ) R, HasSum (fun m => c_seq m * β ^ m) (f β)) :
    ∀ k : ℕ, iteratedDeriv k f 0 = (k.factorial : ℂ) * c_seq k := by
  intro k
  induction k generalizing f c_seq R with
  | zero =>
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have h0 := hsum 0 (mem_ball_self hR)
    have hconst : HasSum (fun m => c_seq m * (0 : ℂ) ^ m) (c_seq 0) := by
      have hsingle : HasSum (fun m => if m = 0 then c_seq 0 else 0) (c_seq 0) :=
        hasSum_ite_eq 0 (c_seq 0)
      refine hsingle.congr_fun fun m => ?_
      cases m with
      | zero => simp
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    exact h0.unique hconst
  | succ k ih =>
    let r₂ : ℝ := 3 * R / 4
    have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
    have hr₂_mem : (r₂ : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le]
      dsimp [r₂]; linarith
    have hs_r2 : Summable (fun m => c_seq m * (r₂ : ℂ) ^ m) := (hsum r₂ hr₂_mem).summable
    have htend : Tendsto (fun m => ‖c_seq m * (r₂ : ℂ) ^ m‖) atTop (𝓝 0) :=
      by simpa only [norm_zero] using hs_r2.tendsto_atTop_zero.norm
    obtain ⟨M, hM⟩ := htend.bddAbove_range
    let M' : ℝ := max M 1
    let c' : ℕ → ℂ := fun m => ((m + 1 : ℕ) : ℂ) * c_seq (m + 1)
    let F : ℕ → ℂ → ℂ := fun m β => c_seq m * β ^ m
    have hF_diff : ∀ m, DifferentiableOn ℂ (F m) (ball 0 (R / 2)) := fun m =>
      (differentiable_const _ |>.mul (differentiable_id.pow m)).differentiableOn
    let u : ℕ → ℝ := fun m => M' * (2 / 3 : ℝ) ^ m
    have hu_sum : Summable u := (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M'
    have hF_bd : ∀ m (β : ℂ), β ∈ ball (0 : ℂ) (R / 2) → ‖F m β‖ ≤ u m := by
      intro m β hβ
      rw [mem_ball_zero_iff] at hβ
      have hM_m : ‖c_seq m‖ * r₂ ^ m ≤ M' := by
        have hle : ‖c_seq m * (r₂ : ℂ) ^ m‖ ≤ M := hM (Set.mem_range_self m)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le] at hle
        exact hle.trans (le_max_left _ _)
      dsimp only [F, u]
      rw [norm_mul, norm_pow]
      have hpow_le : ‖β‖ ^ m ≤ (R / 2) ^ m := pow_le_pow_left₀ (norm_nonneg _) hβ.le m
      have hr2_eq : (R / 2) ^ m = r₂ ^ m * (2 / 3 : ℝ) ^ m := by
        rw [← mul_pow]; congr 1; dsimp [r₂]; field_simp [hR.ne']; ring
      calc ‖c_seq m‖ * ‖β‖ ^ m ≤ ‖c_seq m‖ * (R / 2) ^ m :=
            mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = (‖c_seq m‖ * r₂ ^ m) * (2 / 3 : ℝ) ^ m := by rw [hr2_eq, mul_assoc]
        _ ≤ M' * (2 / 3 : ℝ) ^ m := mul_le_mul_of_nonneg_right hM_m (by positivity)
    have hderiv_sum : ∀ β ∈ ball (0 : ℂ) (R / 2),
        HasSum (fun m => c' m * β ^ m) (deriv f β) := by
      intro β hβ
      have hd := Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff isOpen_ball hF_bd hβ
      have heq_f : deriv (fun w => ∑' m, F m w) β = deriv f β := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (half_le_self hR.le) hβ)] with w hw
        exact (hsum w hw).tsum_eq
      rw [heq_f] at hd
      have hshift := (hasSum_nat_add_iff' 1).mpr hd
      simp only [Finset.sum_range_one] at hshift
      have h0 : deriv (F 0) β = 0 := by simp [F]
      rw [h0, sub_zero] at hshift
      refine hshift.congr_fun fun m => ?_
      dsimp only [F, c']
      have hdd : HasDerivAt (fun w : ℂ => c_seq (m + 1) * w ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * c_seq (m + 1) * β ^ m) β := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_pow (m + 1) β).const_mul (c_seq (m + 1)))
      exact hdd.deriv.symm
    rw [iteratedDeriv_succ', ih (half_pos hR) hderiv_sum]
    dsimp only [c']
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring

set_option maxHeartbeats 1600000 in
lemma iteratedDeriv_mul_at_zero {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R)) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun w => f w * g w) 0 =
      ∑ i ∈ Finset.range (k + 1),
        ((i.factorial : ℂ)⁻¹ * iteratedDeriv i f 0) * (((k - i).factorial : ℂ)⁻¹ * iteratedDeriv (k - i) g 0) := by
  let cf : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0
  let cg : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0
  have hf_sum : ∀ β ∈ ball (0 : ℂ) R, HasSum (fun m => cf m * β ^ m) (f β) := fun β hβ => by
    have h := Complex.hasSum_taylorSeries_on_ball hf hβ
    refine h.congr_fun fun m => ?_
    dsimp only [cf]; rw [sub_zero, smul_eq_mul, smul_eq_mul]; ring
  have hg_sum : ∀ β ∈ ball (0 : ℂ) R, HasSum (fun m => cg m * β ^ m) (g β) := fun β hβ => by
    have h := Complex.hasSum_taylorSeries_on_ball hg hβ
    refine h.congr_fun fun m => ?_
    dsimp only [cg]; rw [sub_zero, smul_eq_mul, smul_eq_mul]; ring
  let r₂ : ℝ := 3 * R / 4
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₂_mem : (r₂ : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le]
    dsimp [r₂]; linarith
  have hcf_norm : ∀ β ∈ ball (0 : ℂ) (R / 2), Summable (fun m => ‖cf m * β ^ m‖) := by
    intro β hβ
    rw [mem_ball_zero_iff] at hβ
    have hs := (hf_sum r₂ hr₂_mem).summable.norm
    obtain ⟨M, hM⟩ := hs.tendsto_atTop_zero.bddAbove_range
    refine ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left (max M 1)).of_norm_bounded
      (fun m => ?_)
    rw [norm_norm, norm_mul, norm_pow]
    have hM_m : ‖cf m‖ * r₂ ^ m ≤ max M 1 := by
      have h1 : ‖cf m * (r₂ : ℂ) ^ m‖ ≤ M := hM (Set.mem_range_self m)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le] at h1
      exact h1.trans (le_max_left _ _)
    have hr2_eq : (R / 2) ^ m = r₂ ^ m * (2 / 3 : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; dsimp [r₂]; field_simp [hR.ne']; ring
    calc ‖cf m‖ * ‖β‖ ^ m ≤ ‖cf m‖ * (R / 2) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ.le m) (norm_nonneg _)
      _ = (‖cf m‖ * r₂ ^ m) * (2 / 3 : ℝ) ^ m := by rw [hr2_eq, mul_assoc]
      _ ≤ max M 1 * (2 / 3 : ℝ) ^ m := mul_le_mul_of_nonneg_right hM_m (by positivity)
  have hcg_norm : ∀ β ∈ ball (0 : ℂ) (R / 2), Summable (fun m => ‖cg m * β ^ m‖) := by
    intro β hβ
    rw [mem_ball_zero_iff] at hβ
    have hs := (hg_sum r₂ hr₂_mem).summable.norm
    obtain ⟨M, hM⟩ := hs.tendsto_atTop_zero.bddAbove_range
    refine ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left (max M 1)).of_norm_bounded
      (fun m => ?_)
    rw [norm_norm, norm_mul, norm_pow]
    have hM_m : ‖cg m‖ * r₂ ^ m ≤ max M 1 := by
      have h1 : ‖cg m * (r₂ : ℂ) ^ m‖ ≤ M := hM (Set.mem_range_self m)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le] at h1
      exact h1.trans (le_max_left _ _)
    have hr2_eq : (R / 2) ^ m = r₂ ^ m * (2 / 3 : ℝ) ^ m := by
      rw [← mul_pow]; congr 1; dsimp [r₂]; field_simp [hR.ne']; ring
    calc ‖cg m‖ * ‖β‖ ^ m ≤ ‖cg m‖ * (R / 2) ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ.le m) (norm_nonneg _)
      _ = (‖cg m‖ * r₂ ^ m) * (2 / 3 : ℝ) ^ m := by rw [hr2_eq, mul_assoc]
      _ ≤ max M 1 * (2 / 3 : ℝ) ^ m := mul_le_mul_of_nonneg_right hM_m (by positivity)
  have hprod_sum : ∀ β ∈ ball (0 : ℂ) (R / 2),
      HasSum (fun m => (∑ i ∈ Finset.range (m + 1), cf i * cg (m - i)) * β ^ m) (f β * g β) := by
    intro β hβ
    have hβ_big : β ∈ ball (0 : ℂ) R := ball_subset_ball (by linarith) hβ
    have hs1 := (hf_sum β hβ_big).summable
    have hs2 := (hg_sum β hβ_big).summable
    have hsn1 := hcf_norm β hβ
    have hsn2 := hcg_norm β hβ
    have hmul_s : Summable (fun p : ℕ × ℕ => (cf p.1 * β ^ p.1) * (cg p.2 * β ^ p.2)) :=
      (by simpa only [norm_mul] using hsn1.mul_of_nonneg hsn2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) :
        Summable fun p : ℕ × ℕ => ‖(cf p.1 * β ^ p.1) * (cg p.2 * β ^ p.2)‖).of_norm
    have hcp := hs1.tsum_mul_tsum_eq_tsum_sum_range hs2 hmul_s
    rw [(hf_sum β hβ_big).tsum_eq, (hg_sum β hβ_big).tsum_eq] at hcp
    have hsum_range := summable_sum_mul_range_of_summable_mul
      (f := fun i => cf i * β ^ i) (g := fun j => cg j * β ^ j) hmul_s
    have heq_fn : (fun m => ∑ i ∈ Finset.range (m + 1), (cf i * β ^ i) * (cg (m - i) * β ^ (m - i))) =
        fun m => (∑ i ∈ Finset.range (m + 1), cf i * cg (m - i)) * β ^ m := by
      ext m
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      calc (cf i * β ^ i) * (cg (m - i) * β ^ (m - i))
          = (cf i * cg (m - i)) * (β ^ i * β ^ (m - i)) := by ring
        _ = (cf i * cg (m - i)) * β ^ (i + (m - i)) := by rw [← pow_add]
        _ = (cf i * cg (m - i)) * β ^ m := by rw [Nat.add_sub_of_le (by omega)]
    rw [hcp, ← heq_fn]
    simpa only [heq_fn] using hsum_range.hasSum
  have hid := iteratedDeriv_zero_eq_of_hasSum_ball (half_pos hR) hprod_sum k
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hid, ← mul_assoc, inv_mul_cancel₀ hfk, one_mul]

noncomputable def powSumPoly : ℕ → (ℕ → ℂ[X]) → ℕ → ℂ[X]
  | 0, _, k => if k = 0 then 1 else 0
  | m + 1, p, k => ∑ i ∈ Finset.range (k + 1), p i * powSumPoly m p (k - i)

lemma iteratedDeriv_pow_at_zero {w : ℂ → ℂ} {p : ℕ → ℂ[X]} {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : DifferentiableOn ℂ w (ball 0 R)) :
    ∀ m k : ℕ, (∀ j ≤ k, (j.factorial : ℂ)⁻¹ * iteratedDeriv j w 0 = (p j).eval z) →
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun β => w β ^ m) 0 = (powSumPoly m p k).eval z := by
  intro m
  induction m with
  | zero =>
    intro k _
    simp only [pow_zero, powSumPoly]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, eval_zero]
      rw [iteratedDeriv_const, if_neg (Nat.succ_ne_zero k), mul_zero]
  | succ m ih =>
    intro k hcoeff
    have heq : (fun β => w β ^ (m + 1)) = fun β => w β * (w β ^ m) := by ext β; rw [pow_succ']
    rw [heq]
    have hmul := iteratedDeriv_mul_at_zero (f := w) (g := fun β => w β ^ m) hR hw (hw.pow m) k
    rw [hmul]
    simp only [powSumPoly, eval_finsetSum, eval_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hcoeff i (by omega), ih (k - i) (fun j hj => hcoeff j (by omega))]

noncomputable def pochC (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => pochC a k * (a + (k : ℂ))

lemma pochC_eq_prod (a : ℂ) (k : ℕ) :
    pochC a k = ∏ i ∈ Finset.range k, (a + (i : ℂ)) := by
  induction k with
  | zero => simp [pochC]
  | succ k ih => rw [pochC, Finset.prod_range_succ, ih]

lemma pochC_mul_add_one (n k : ℕ) (hn : 0 < n) :
    ((n * k + 1 : ℕ) : ℂ) * pochC (1 / (n : ℂ)) k = pochC (1 + 1 / (n : ℂ)) k := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  induction k with
  | zero => simp [pochC]
  | succ k ih =>
    rw [pochC, pochC]
    have h1 : ((n * (k + 1) + 1 : ℕ) : ℂ) * (1 / (n : ℂ) + (k : ℂ)) =
        (1 + 1 / (n : ℂ) + (k : ℂ)) * ((n * k + 1 : ℕ) : ℂ) := by
      push_cast; field_simp [hn_ne]; ring
    calc ((n * (k + 1) + 1 : ℕ) : ℂ) * (pochC (1 / (n : ℂ)) k * (1 / (n : ℂ) + (k : ℂ)))
        = pochC (1 / (n : ℂ)) k * (((n * (k + 1) + 1 : ℕ) : ℂ) * (1 / (n : ℂ) + (k : ℂ))) := by ring
      _ = pochC (1 / (n : ℂ)) k * ((1 + 1 / (n : ℂ) + (k : ℂ)) * ((n * k + 1 : ℕ) : ℂ)) := by rw [h1]
      _ = (((n * k + 1 : ℕ) : ℂ) * pochC (1 / (n : ℂ)) k) * (1 + 1 / (n : ℂ) + (k : ℂ)) := by ring
      _ = pochC (1 + 1 / (n : ℂ)) k * (1 + 1 / (n : ℂ) + (k : ℂ)) := by rw [ih]

lemma chu_vandermonde_poch (a b : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (pochC a i / (i.factorial : ℂ)) * (pochC b (k - i) / ((k - i).factorial : ℂ)) =
      pochC (a + b) k / (k.factorial : ℂ) := by
  induction k with
  | zero => simp [pochC]
  | succ k ih =>
    have hid_choose : ∀ n' : ℕ, ∀ x y : ℂ,
        ∑ i ∈ Finset.range (n' + 1), ((n'.choose i : ℂ)) * pochC x i * pochC y (n' - i) =
          pochC (x + y) n' := by
      intro n'
      induction n' with
      | zero => intro x y; simp [pochC]
      | succ m ihm =>
        intro x y
        have hlhs : pochC (x + y) (m + 1) =
            ∑ i ∈ Finset.range (m + 1),
              ((m.choose i : ℂ)) * pochC x i * pochC y (m - i) * ((x + (i : ℂ)) + (y + ((m - i : ℕ) : ℂ))) := by
          rw [pochC]
          have hxy_m : ∀ i ∈ Finset.range (m + 1), (x + y + (m : ℂ)) = (x + (i : ℂ)) + (y + ((m - i : ℕ) : ℂ)) := by
            intro i hi
            rw [Finset.mem_range] at hi
            have heq_m : (i : ℂ) + ((m - i : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast Nat.add_sub_of_le (by omega)
            rw [← heq_m]; ring
          calc pochC (x + y) m * (x + y + (m : ℂ))
              = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * pochC x i * pochC y (m - i)) *
                  (x + y + (m : ℂ)) := by rw [ihm x y]
            _ = ∑ i ∈ Finset.range (m + 1),
                  (m.choose i : ℂ) * pochC x i * pochC y (m - i) * (x + y + (m : ℂ)) := Finset.sum_mul _ _ _
            _ = _ := Finset.sum_congr rfl fun i hi => by rw [hxy_m i hi]
        rw [hlhs]
        have hdist_add : ∀ i,
            (m.choose i : ℂ) * pochC x i * pochC y (m - i) * ((x + (i : ℂ)) + (y + ((m - i : ℕ) : ℂ))) =
              (m.choose i : ℂ) * pochC x i * pochC y (m - i) * (x + (i : ℂ)) +
              (m.choose i : ℂ) * pochC x i * pochC y (m - i) * (y + ((m - i : ℕ) : ℂ)) :=
          fun i => mul_add _ _ _
        simp_rw [hdist_add]
        rw [Finset.sum_add_distrib]
        have hpart1 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * pochC x i * pochC y (m - i) * (x + (i : ℂ)) =
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * pochC x (i + 1) * pochC y (m - i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pochC]; ring
        have hpart2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * pochC x i * pochC y (m - i) * (y + ((m - i : ℕ) : ℂ)) =
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * pochC x i * pochC y (m - i + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pochC]; ring
        rw [hpart1, hpart2, Finset.sum_range_succ' _ (m + 1)]
        have hsplit : ∑ i ∈ Finset.range (m + 1), ((m + 1).choose (i + 1) : ℂ) * pochC x (i + 1) * pochC y (m + 1 - (i + 1)) =
            ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℂ) + (m.choose (i + 1) : ℂ)) * pochC x (i + 1) * pochC y (m - i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
        rw [hsplit]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        have hshift2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * pochC x i * pochC y (m - i + 1) =
            ((m + 1).choose 0 : ℂ) * pochC x 0 * pochC y (m + 1 - 0) +
            ∑ i ∈ Finset.range (m + 1), (m.choose (i + 1) : ℂ) * pochC x (i + 1) * pochC y (m - i) := by
          rw [Finset.sum_range_succ' (fun i => (m.choose i : ℂ) * pochC x i * pochC y (m - i + 1)) m]
          cases m with
          | zero => simp
          | succ m' =>
            rw [Finset.sum_range_succ (fun i => ((m' + 1).choose (i + 1) : ℂ) * pochC x (i + 1) * pochC y (m' + 1 - i))]
            have h0c : ((m' + 1 + 1).choose 0 : ℂ) = ((m' + 1).choose 0 : ℂ) := by simp
            have hm_zero : ((m' + 1).choose (m' + 1 + 1) : ℂ) = 0 := by
              rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
            simp only [hm_zero, zero_mul, add_zero, h0c]
            have hsub_eq : ∀ i ∈ Finset.range (m' + 1), m' + 1 - (i + 1) + 1 = m' + 1 - i := fun i hi => by
              rw [Finset.mem_range] at hi; omega
            have hsum_eq : ∑ i ∈ Finset.range (m' + 1), ((m' + 1).choose (i + 1) : ℂ) * pochC x (i + 1) * pochC y (m' + 1 - (i + 1) + 1) =
                ∑ i ∈ Finset.range (m' + 1), ((m' + 1).choose (i + 1) : ℂ) * pochC x (i + 1) * pochC y (m' + 1 - i) :=
              Finset.sum_congr rfl fun i hi => by rw [hsub_eq i hi]
            rw [hsum_eq, add_comm]
            congr 1
        rw [hshift2]; ring
    have hcv := hid_choose (k + 1) a b
    have hfk : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hfk, Finset.sum_mul]
    rw [← hcv]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfki : (((k + 1 - i).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbinom : ((k + 1).choose i : ℂ) * (i.factorial : ℂ) * (((k + 1 - i).factorial : ℕ) : ℂ) = (((k + 1).factorial : ℕ) : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ k + 1)
    calc (pochC a i / (i.factorial : ℂ)) * (pochC b (k + 1 - i) / ((k + 1 - i).factorial : ℂ)) * (((k + 1).factorial : ℕ) : ℂ)
        = pochC a i * pochC b (k + 1 - i) * ((((k + 1).factorial : ℕ) : ℂ) / ((i.factorial : ℂ) * ((k + 1 - i).factorial : ℂ))) := by ring
      _ = pochC a i * pochC b (k + 1 - i) * ((k + 1).choose i : ℂ) := by
            rw [← hbinom]; field_simp [hfi, hfki]
      _ = ((k + 1).choose i : ℂ) * pochC a i * pochC b (k + 1 - i) := by ring

lemma coeff_mul_of_natDegree_le {R : Type*} [CommSemiring R] {p q : R[X]} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  rw [coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro ij hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases h1 : d₁ < ij.1
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have hne' : ij.1 ≠ d₁ ∨ ij.2 ≠ d₂ := by by_contra hcon; push Not at hcon; exact hne (Prod.ext hcon.1 hcon.2)
      have h2 : d₂ < ij.2 := by omega
      have h0 : q.coeff ij.2 = 0 := coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2)
      rw [h0, mul_zero]
  · simp

noncomputable def powSumSeq (m : ℕ) (L : ℕ → ℂ) (k : ℕ) : ℂ :=
  match m with
  | 0 => if k = 0 then 1 else 0
  | m + 1 => ∑ i ∈ Finset.range (k + 1), L i * powSumSeq m L (k - i)

lemma powSumPoly_natDegree_and_coeff {n : ℕ} (p : ℕ → ℂ[X]) (L : ℕ → ℂ)
    (hp_deg : ∀ k, (p k).natDegree ≤ n * k + 1)
    (hp_coeff : ∀ k, (p k).coeff (n * k + 1) = L k) :
    ∀ m k : ℕ, (powSumPoly m p k).natDegree ≤ n * k + m ∧
      (powSumPoly m p k).coeff (n * k + m) = powSumSeq m L k := by
  intro m
  induction m with
  | zero =>
    intro k
    cases k <;> simp [powSumPoly, powSumSeq]
  | succ m ih =>
    intro k
    simp only [powSumPoly, powSumSeq]
    have hdeg_term : ∀ i ∈ Finset.range (k + 1),
        (p i * powSumPoly m p (k - i)).natDegree ≤ n * k + (m + 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      refine (natDegree_mul_le).trans ?_
      have h1 := hp_deg i
      have h2 := (ih (k - i)).1
      have hik : n * i + n * (k - i) = n * k := by
        rw [← mul_add, Nat.add_sub_of_le (by omega)]
      omega
    refine ⟨(natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => hdeg_term i hi), ?_⟩
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hd1 := hp_deg i
    have hd2 := (ih (k - i)).1
    have hsum_deg : (n * i + 1) + (n * (k - i) + m) = n * k + (m + 1) := by
      have hik : n * i + n * (k - i) = n * k := by
        rw [← mul_add, Nat.add_sub_of_le (by omega)]
      omega
    rw [← hsum_deg, coeff_mul_of_natDegree_le hd1 hd2, hp_coeff i, (ih (k - i)).2]

lemma powSumSeq_poch_eq (a : ℂ) (m k : ℕ) :
    powSumSeq m (fun i => pochC a i / (i.factorial : ℂ)) k = pochC ((m : ℂ) * a) k / (k.factorial : ℂ) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [powSumSeq, pochC]
    | succ k =>
      simp only [powSumSeq, Nat.cast_zero, zero_mul, pochC_eq_prod, zero_add, if_neg (Nat.succ_ne_zero k)]
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp), zero_div]
  | succ m ih =>
    simp only [powSumSeq]
    have heq : ∑ i ∈ Finset.range (k + 1), (pochC a i / (i.factorial : ℂ)) * powSumSeq m (fun j => pochC a j / (j.factorial : ℂ)) (k - i) =
        ∑ i ∈ Finset.range (k + 1), (pochC a i / (i.factorial : ℂ)) * (pochC ((m : ℂ) * a) (k - i) / ((k - i).factorial : ℂ)) :=
      Finset.sum_congr rfl fun i _ => by rw [ih (k - i)]
    rw [heq, chu_vandermonde_poch a ((m : ℂ) * a) k]
    congr 2; push_cast; ring

lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (k : ℕ) (x : ℂ)
    (hf : ∀ i ∈ s, ContDiffAt ℂ k (f i) x) :
    iteratedDeriv k (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, iteratedDeriv k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedDeriv_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : ContDiffAt ℂ k (f a) x := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiffAt ℂ k (fun z => ∑ i ∈ s, f i z) x :=
      ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [iteratedDeriv_fun_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

noncomputable def φ_step (n : ℕ) (c_q : ℕ → ℕ → ℂ) (p : ℕ → ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (((k + 1 : ℕ) : ℂ)⁻¹) *
    (C (n : ℂ)⁻¹ * powSumPoly (n + 1) p k +
      ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), C (c_q d i) * powSumPoly d p (k - i))

noncomputable def φ_prefix (n : ℕ) (c_q : ℕ → ℕ → ℂ) : ℕ → (ℕ → ℂ[X])
  | 0 => fun _ => X
  | k + 1 => fun j => if j ≤ k then φ_prefix n c_q k j else φ_step n c_q (φ_prefix n c_q k) k

noncomputable def φ_polySeq (n : ℕ) (c_q : ℕ → ℕ → ℂ) (k : ℕ) : ℂ[X] :=
  φ_prefix n c_q k k

lemma φ_prefix_agree (n : ℕ) (c_q : ℕ → ℕ → ℂ) :
    ∀ k j : ℕ, j ≤ k → φ_prefix n c_q k j = φ_polySeq n c_q j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.le_zero.mp hj
    subst this; rfl
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp hlt
      dsimp only [φ_prefix]
      rw [if_pos hjk, ih j hjk]
    · rfl

lemma powSumPoly_congr {m : ℕ} {p₁ p₂ : ℕ → ℂ[X]} {k : ℕ} (h : ∀ j ≤ k, p₁ j = p₂ j) :
    powSumPoly m p₁ k = powSumPoly m p₂ k := by
  induction m generalizing k with
  | zero => simp [powSumPoly]
  | succ m ih =>
    simp only [powSumPoly]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [h i (by omega), ih (fun j hj => h j (by omega))]

lemma φ_polySeq_zero (n : ℕ) (c_q : ℕ → ℕ → ℂ) : φ_polySeq n c_q 0 = X := rfl

lemma φ_polySeq_succ (n : ℕ) (c_q : ℕ → ℕ → ℂ) (k : ℕ) :
    φ_polySeq n c_q (k + 1) = φ_step n c_q (φ_polySeq n c_q) k := by
  dsimp only [φ_polySeq, φ_prefix]
  rw [if_neg (Nat.not_succ_le_self k)]
  dsimp only [φ_step]
  have hagr : ∀ j ≤ k, φ_prefix n c_q k j = φ_polySeq n c_q j := φ_prefix_agree n c_q k
  congr 1
  congr 1
  · congr 1; exact powSumPoly_congr hagr
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    exact powSumPoly_congr (fun j hj => hagr j (by omega))

noncomputable def A_prefix (φ_p : ℕ → ℂ[X]) : ℕ → (ℕ → ℂ[X])
  | 0 => fun _ => 1
  | k + 1 => fun j => if j ≤ k then A_prefix φ_p k j else
      C (1 / 2 : ℂ) * ((φ_p (k + 1)).derivative -
        ∑ i ∈ Finset.Ioo 0 (k + 1), A_prefix φ_p k i * A_prefix φ_p k (k + 1 - i))

noncomputable def A_polySeq (φ_p : ℕ → ℂ[X]) (k : ℕ) : ℂ[X] :=
  A_prefix φ_p k k

lemma A_prefix_agree (φ_p : ℕ → ℂ[X]) :
    ∀ k j : ℕ, j ≤ k → A_prefix φ_p k j = A_polySeq φ_p j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.le_zero.mp hj
    subst this; rfl
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp hlt
      dsimp only [A_prefix]
      rw [if_pos hjk, ih j hjk]
    · rfl

lemma A_polySeq_zero (φ_p : ℕ → ℂ[X]) : A_polySeq φ_p 0 = 1 := rfl

lemma A_polySeq_succ (φ_p : ℕ → ℂ[X]) (k : ℕ) :
    A_polySeq φ_p (k + 1) = C (1 / 2 : ℂ) * ((φ_p (k + 1)).derivative -
      ∑ i ∈ Finset.Ioo 0 (k + 1), A_polySeq φ_p i * A_polySeq φ_p (k + 1 - i)) := by
  change A_prefix φ_p (k + 1) (k + 1) = _
  dsimp only [A_prefix]; rw [if_neg (by omega)]
  have hagr := A_prefix_agree φ_p k
  exact congrArg (fun S => C (1 / 2 : ℂ) * ((φ_p (k + 1)).derivative - S))
    (Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_Ioo] at hi
      rw [hagr i (by omega), hagr (k + 1 - i) (by omega)])

private lemma holomorphic_sqrt_ball {R₀ : ℝ} (hR₀_pos : 0 < R₀) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 R₀)) (hg_ne : ∀ β ∈ ball (0 : ℂ) R₀, g β ≠ 0)
    (hg0 : g 0 = 1) :
    ∃ S : ℂ → ℂ, ContinuousOn S (ball 0 R₀) ∧ DifferentiableOn ℂ S (ball 0 R₀) ∧
      S 0 = 1 ∧ ∀ β, S β ^ 2 = g β := by
  have hsc : IsSimplyConnected (ball (0 : ℂ) R₀) := by
    haveI : ContractibleSpace (ball (0 : ℂ) R₀) :=
      (convex_ball (0 : ℂ) R₀).contractibleSpace (Metric.nonempty_ball.mpr hR₀_pos)
    exact SimplyConnectedSpace.ofContractible (ball (0 : ℂ) R₀)
  obtain ⟨S_raw, hS_raw_cont, hS_raw_sq⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
    hg_diff.continuousOn (by rintro ⟨β, hβ, heq⟩; exact hg_ne β hβ heq) (by norm_num : 2 ≠ 0)
  have hS0_sq : S_raw 0 ^ 2 = 1 := by rw [hS_raw_sq 0, hg0]
  let S : ℂ → ℂ := fun β => if S_raw 0 = 1 then S_raw β else -S_raw β
  have hS_cont : ContinuousOn S (ball 0 R₀) := by dsimp only [S]; split_ifs <;> [exact hS_raw_cont; exact hS_raw_cont.neg]
  have hS_sq : ∀ β, S β ^ 2 = g β := fun β => by dsimp only [S]; split_ifs <;> simp [hS_raw_sq β]
  have hS_0 : S 0 = 1 := by dsimp only [S]; rcases sq_eq_one_iff.mp hS0_sq with h1 | h1 <;> simp [h1]
  have hS_diff : DifferentiableOn ℂ S (ball 0 R₀) := fun β₀ hβ₀ => by
    have hg_da : DifferentiableAt ℂ g β₀ := hg_diff.differentiableAt (isOpen_ball.mem_nhds hβ₀)
    have hS_ca : ContinuousAt S β₀ := hS_cont.continuousAt (isOpen_ball.mem_nhds hβ₀)
    have hS_ne : S β₀ ≠ 0 := fun h0 => hg_ne β₀ hβ₀ (by simpa [h0] using (hS_sq β₀).symm)
    have htend_sum : Tendsto (fun β => S β + S β₀) (𝓝[≠] β₀) (𝓝 (2 * S β₀)) := by
      simpa [two_mul] using (hS_ca.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    have hdiv := (hasDerivAt_iff_tendsto_slope.mp hg_da.hasDerivAt).div htend_sum (mul_ne_zero (by norm_num) hS_ne)
    have hslope_S : Tendsto (slope S β₀) (𝓝[≠] β₀) (𝓝 (deriv g β₀ / (2 * S β₀))) := by
      refine hdiv.congr' ?_
      filter_upwards [htend_sum.eventually_ne (mul_ne_zero (by norm_num) hS_ne), self_mem_nhdsWithin] with β hsumβ hneβ
      simp only [Pi.div_apply, slope_def_field]
      rw [← hS_sq β, ← hS_sq β₀, show S β ^ 2 - S β₀ ^ 2 = (S β - S β₀) * (S β + S β₀) by ring]
      field_simp [sub_ne_zero.mpr hneβ, hsumβ]
    exact (hasDerivAt_iff_tendsto_slope.mpr hslope_S).differentiableAt.differentiableWithinAt
  exact ⟨S, hS_cont, hS_diff, hS_0, hS_sq⟩

private lemma phi_polySeq_deg_lead {n : ℕ} (hn : 2 ≤ n) (c_q : ℕ → ℕ → ℂ) :
    ∀ k : ℕ, (φ_polySeq n c_q k).natDegree ≤ n * k + 1 ∧
      (φ_polySeq n c_q k).coeff (n * k + 1) = pochC (1 / (n : ℂ)) k / (k.factorial : ℂ) := by
  let φ_p := φ_polySeq n c_q
  let L_φ : ℕ → ℂ := fun k => pochC (1 / (n : ℂ)) k / (k.factorial : ℂ)
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [φ_p, φ_polySeq_zero, L_φ, pochC]
    | succ k =>
      have hih_le : ∀ j ≤ k, (φ_p j).natDegree ≤ n * j + 1 ∧ (φ_p j).coeff (n * j + 1) = L_φ j :=
        fun j hj => ih j (Nat.lt_succ_of_le hj)
      let p_cut : ℕ → ℂ[X] := fun j => if j ≤ k then φ_p j else (L_φ j) • X ^ (n * j + 1)
      have hpc_deg : ∀ j, (p_cut j).natDegree ≤ n * j + 1 := fun j => by
        dsimp only [p_cut]; split_ifs with hj <;> [exact (hih_le j hj).1; exact (natDegree_smul_le _ _).trans (natDegree_X_pow_le _)]
      have hpc_coeff : ∀ j, (p_cut j).coeff (n * j + 1) = L_φ j := fun j => by
        dsimp only [p_cut]; split_ifs with hj <;> [exact (hih_le j hj).2; simp [coeff_smul, coeff_X_pow]]
      have hpsp_congr : ∀ m r, r ≤ k → powSumPoly m φ_p r = powSumPoly m p_cut r := fun m r hr =>
        powSumPoly_congr fun j hj => by simp [p_cut, hj.trans hr]
      have hmain := powSumPoly_natDegree_and_coeff p_cut L_φ hpc_deg hpc_coeff
      have h1_deg : (C (n : ℂ)⁻¹ * powSumPoly (n + 1) φ_p k).natDegree ≤ n * (k + 1) + 1 := by
        rw [hpsp_congr (n + 1) k le_rfl]
        exact (natDegree_C_mul_le _ _).trans ((hmain (n + 1) k).1.trans (le_of_eq (by ring)))
      have hsum_tail_deg : (∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1),
          C (c_q d i) * powSumPoly d φ_p (k - i)).natDegree < n * (k + 1) + 1 := by
        refine (natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (Nat.zero_lt_succ _)).mpr fun d hd => ?_)
        refine (natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (Nat.zero_lt_succ _)).mpr fun i hi => ?_)
        rw [Finset.mem_range] at hd hi; dsimp only [Function.comp_apply]; rw [hpsp_congr d (k - i) (by omega)]
        refine (natDegree_C_mul_le _ _).trans_lt ((hmain d (k - i)).1.trans_lt ?_)
        have hmul_le : n * (k - i) ≤ n * k := Nat.mul_le_mul_left n (Nat.sub_le k i)
        rw [Nat.mul_add, mul_one]; omega
      change (φ_p (k + 1)).natDegree ≤ n * (k + 1) + 1 ∧ (φ_p (k + 1)).coeff (n * (k + 1) + 1) = pochC (1 / (n : ℂ)) (k + 1) / ((k + 1).factorial : ℂ)
      rw [show φ_p (k + 1) = φ_step n c_q φ_p k from φ_polySeq_succ n c_q k]; dsimp only [φ_step]
      refine ⟨(natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le h1_deg hsum_tail_deg.le)), ?_⟩
      rw [coeff_C_mul, coeff_add, coeff_eq_zero_of_natDegree_lt hsum_tail_deg, add_zero, coeff_C_mul,
        hpsp_congr (n + 1) k le_rfl, show n * (k + 1) + 1 = n * k + (n + 1) by ring, (hmain (n + 1) k).2, powSumSeq_poch_eq]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [show ((n + 1 : ℕ) : ℂ) * (1 / (n : ℂ)) = 1 + 1 / (n : ℂ) by push_cast; field_simp [hn_ne],
        ← pochC_mul_add_one n k (by omega)]
      rw [pochC, Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp [hn_ne, hfk_ne]; ring

private lemma A_polySeq_pow2_eq (φ_p : ℕ → ℂ[X]) (hφ0 : φ_p 0 = X) :
    ∀ k : ℕ, powSumPoly 2 (A_polySeq φ_p) k = (φ_p k).derivative := by
  let A_p := A_polySeq φ_p
  intro k; cases k with
  | zero => simp [powSumPoly, A_p, A_polySeq_zero, hφ0]
  | succ k =>
    change ∑ i ∈ Finset.range (k + 2), A_p i * powSumPoly 1 A_p (k + 1 - i) = (φ_p (k + 1)).derivative
    have hpsp1 : ∀ m, powSumPoly 1 A_p m = A_p m := fun m => by
      simp only [powSumPoly]
      exact Finset.sum_eq_single m (fun j hj_mem hj => by
        rw [Finset.mem_range] at hj_mem
        rw [if_neg (by omega), mul_zero])
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h)
      |>.trans (by simp)
    simp_rw [hpsp1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.sub_self, show A_p 0 = 1 from A_polySeq_zero φ_p, one_mul, mul_one]
    have hmid : ∑ i ∈ Finset.range k, A_p (i + 1) * A_p (k + 1 - (i + 1)) =
        ∑ i ∈ Finset.Ioo 0 (k + 1), A_p i * A_p (k + 1 - i) := by
      symm; refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ioo] at hi; rw [Finset.mem_range]; omega
      · intro i hi j hj hij; rw [Finset.mem_Ioo] at hi hj; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro i hi; rw [Finset.mem_Ioo] at hi; rw [show i - 1 + 1 = i by omega]
    rw [hmid, show A_p (k + 1) = C (1 / 2 : ℂ) * ((φ_p (k + 1)).derivative -
        ∑ i ∈ Finset.Ioo 0 (k + 1), A_p i * A_p (k + 1 - i)) from A_polySeq_succ φ_p k]
    have hc2 : C (1 / 2 : ℂ) + C (1 / 2 : ℂ) = 1 := by rw [← C_add]; norm_num
    calc _ = (C (1 / 2 : ℂ) + C (1 / 2 : ℂ)) * ((φ_p (k + 1)).derivative -
              ∑ i ∈ Finset.Ioo 0 (k + 1), A_p i * A_p (k + 1 - i)) +
            ∑ i ∈ Finset.Ioo 0 (k + 1), A_p i * A_p (k + 1 - i) := by ring
      _ = (φ_p (k + 1)).derivative := by rw [hc2, one_mul]; ring

private lemma A_polySeq_deg_lead {n : ℕ} (hn : 2 ≤ n) (φ_p : ℕ → ℂ[X])
    (hφ_deg : ∀ k : ℕ, (φ_p k).natDegree ≤ n * k + 1 ∧
      (φ_p k).coeff (n * k + 1) = pochC (1 / (n : ℂ)) k / (k.factorial : ℂ)) :
    ∀ k : ℕ, (A_polySeq φ_p k).natDegree ≤ n * k ∧
      (A_polySeq φ_p k).coeff (n * k) = pochC ((1 + 1 / (n : ℂ)) / 2) k / (k.factorial : ℂ) := by
  let A_p := A_polySeq φ_p
  let a_c : ℂ := (1 + 1 / (n : ℂ)) / 2
  let L_A : ℕ → ℂ := fun k => pochC a_c k / (k.factorial : ℂ)
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [A_p, A_polySeq_zero, L_A, pochC]
    | succ k =>
      have hih_le : ∀ j ≤ k, (A_p j).natDegree ≤ n * j ∧ (A_p j).coeff (n * j) = L_A j :=
        fun j hj => ih j (Nat.lt_succ_of_le hj)
      have hder_deg : ((φ_p (k + 1)).derivative).natDegree ≤ n * (k + 1) :=
        (natDegree_derivative_le (φ_p (k + 1))).trans (by have := (hφ_deg (k + 1)).1; omega)
      have hmid_deg : (∑ i ∈ Finset.Ioo 0 (k + 1), A_p i * A_p (k + 1 - i)).natDegree ≤ n * (k + 1) := by
        refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i hi => natDegree_mul_le.trans ?_)
        rw [Finset.mem_Ioo] at hi
        have d1 := (hih_le i (by omega)).1; have d2 := (hih_le (k + 1 - i) (by omega)).1
        have hik : n * i + n * (k + 1 - i) = n * (k + 1) := by rw [← mul_add, Nat.add_sub_of_le (by omega)]
        omega
      have hrec : A_p (k + 1) = C (1 / 2 : ℂ) * ((φ_p (k + 1)).derivative -
          ∑ i ∈ Finset.Ioo 0 (k + 1), A_p i * A_p (k + 1 - i)) := A_polySeq_succ φ_p k
      refine ⟨by change (A_p (k + 1)).natDegree ≤ n * (k + 1); rw [hrec]; exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hder_deg hmid_deg)), ?_⟩
      change (A_p (k + 1)).coeff (n * (k + 1)) = _
      rw [hrec, coeff_C_mul, coeff_sub, coeff_derivative, (hφ_deg (k + 1)).2, finsetSum_coeff]
      have hmid_coeff : ∑ i ∈ Finset.Ioo 0 (k + 1), (A_p i * A_p (k + 1 - i)).coeff (n * (k + 1)) =
          ∑ i ∈ Finset.Ioo 0 (k + 1), L_A i * L_A (k + 1 - i) := Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_Ioo] at hi
        have hik : n * i + n * (k + 1 - i) = n * (k + 1) := by rw [← mul_add, Nat.add_sub_of_le (by omega)]
        rw [← hik, coeff_mul_of_natDegree_le (hih_le i (by omega)).1 (hih_le (k + 1 - i) (by omega)).1,
          (hih_le i (by omega)).2, (hih_le (k + 1 - i) (by omega)).2]
      have hchu := chu_vandermonde_poch a_c a_c (k + 1)
      rw [show a_c + a_c = 2 * a_c by ring, Finset.sum_range_succ, Finset.sum_range_succ'] at hchu
      have hchu_mid : ∑ i ∈ Finset.range k, (pochC a_c (i + 1) / ((i + 1).factorial : ℂ)) *
          (pochC a_c (k + 1 - (i + 1)) / ((k + 1 - (i + 1)).factorial : ℂ)) =
          ∑ i ∈ Finset.Ioo 0 (k + 1), L_A i * L_A (k + 1 - i) := by
        symm; refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ioo] at hi; rw [Finset.mem_range]; omega
        · intro i hi j hj hij; rw [Finset.mem_Ioo] at hi hj; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by simp⟩
        · intro i hi; rw [Finset.mem_Ioo] at hi; rw [show i - 1 + 1 = i by omega]
      have hsum_eq : pochC (2 * a_c) (k + 1) / ((k + 1).factorial : ℂ) =
          2 * L_A (k + 1) + ∑ i ∈ Finset.Ioo 0 (k + 1), L_A i * L_A (k + 1 - i) := by
        rw [← hchu, ← hchu_mid]; dsimp only [L_A]
        simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pochC, one_mul, mul_one]; ring
      have hL_der : (pochC (1 / (n : ℂ)) (k + 1) / ((k + 1).factorial : ℂ)) * ((n * (k + 1) + 1 : ℕ) : ℂ) =
          pochC (2 * a_c) (k + 1) / ((k + 1).factorial : ℂ) := by
        dsimp only [a_c]
        rw [show 2 * ((1 + 1 / (n : ℂ)) / 2) = 1 + 1 / (n : ℂ) by ring, ← pochC_mul_add_one n (k + 1) (by omega)]
        ring
      push_cast at hL_der ⊢
      rw [hmid_coeff, hL_der, hsum_eq]; ring

private lemma mobius_flow_parseval_on_disk {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    {g : ℂ → ℂ} {φ_p A_p : ℕ → ℂ[X]} (z : ℂ)
    (hg_diff : DifferentiableOn ℂ g (ball 0 R₀)) (hg_ne : ∀ β ∈ ball (0 : ℂ) R₀, g β ≠ 0) (hg0 : g 0 = 1)
    (hA_pow2 : ∀ k, powSumPoly 2 A_p k = (φ_p k).derivative) (hA0 : A_p 0 = 1)
    (hderiv_hasSum : ∀ β ∈ ball (0 : ℂ) R₀, HasSum (fun k => (φ_p k).derivative.eval z * β ^ k) (g β))
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < R₀) :
    HasSum (fun k : ℕ => ‖(A_p k).eval z‖ ^ 2 * (r ^ 2) ^ k)
      ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖) := by
  obtain ⟨S, _, hS_diff, hS_0, hS_sq⟩ := holomorphic_sqrt_ball hR₀_pos hg_diff hg_ne hg0
  let b_seq : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k S 0
  have hb_eq_A : ∀ k : ℕ, b_seq k = (A_p k).eval z := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [b_seq, hS_0, hA0]
      | succ k =>
        have hid_sq := iteratedDeriv_zero_eq_of_hasSum_ball (f := fun β => S β ^ 2) hR₀_pos
          (fun β hβ => by rw [hS_sq β]; exact hderiv_hasSum β hβ) (k + 1)
        have hmul_id := iteratedDeriv_mul_at_zero hR₀_pos hS_diff hS_diff (k + 1)
        have hfk1 : (((k + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hid_eq : ((((k + 1).factorial : ℕ) : ℂ)⁻¹) * iteratedDeriv (k + 1) (fun w => S w * S w) 0 =
            (powSumPoly 2 A_p (k + 1)).eval z := by
          simp_rw [← sq]; rw [hid_sq, ← mul_assoc, inv_mul_cancel₀ hfk1, one_mul, hA_pow2 (k + 1)]
        rw [hid_eq] at hmul_id
        change (powSumPoly 2 A_p (k + 1)).eval z = ∑ i ∈ Finset.range (k + 2), b_seq i * b_seq (k + 1 - i) at hmul_id
        have hpow2 : powSumPoly 2 A_p (k + 1) = ∑ i ∈ Finset.range (k + 2), A_p i * A_p (k + 1 - i) := by
          change ∑ i ∈ Finset.range (k + 2), A_p i * powSumPoly 1 A_p (k + 1 - i) = _
          refine Finset.sum_congr rfl fun m _ => congrArg (A_p m * ·) ?_
          simp only [powSumPoly]
          exact (Finset.sum_eq_single (k + 1 - m) (fun j hj_mem hj => by
            rw [Finset.mem_range] at hj_mem; rw [if_neg (by omega), mul_zero])
            (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)).trans (by simp)
        rw [hpow2, eval_finsetSum] at hmul_id
        simp_rw [eval_mul] at hmul_id
        have hb0 : b_seq 0 = 1 := by simp [b_seq, hS_0]
        have hA0z : (A_p 0).eval z = 1 := by simp [hA0]
        conv_lhs at hmul_id => rw [Finset.sum_range_succ, Finset.sum_range_succ']
        conv_rhs at hmul_id => rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.sub_self, hb0, hA0z, one_mul, mul_one] at hmul_id
        have hmid_eq : ∑ i ∈ Finset.range k, b_seq (i + 1) * b_seq (k + 1 - (i + 1)) =
            ∑ i ∈ Finset.range k, (A_p (i + 1)).eval z * (A_p (k + 1 - (i + 1))).eval z :=
          Finset.sum_congr rfl fun i hi => by rw [Finset.mem_range] at hi; rw [ih (i + 1) (by omega), ih (k + 1 - (i + 1)) (by omega)]
        rw [hmid_eq] at hmul_id; dsimp only [b_seq] at hmul_id ⊢; linear_combination -hmul_id / 2
  have hS_sum : ∀ u : ℂ, ‖u‖ = 1 → HasSum (fun k : ℕ => ((A_p k).eval z * (r : ℂ) ^ k) * u ^ k) (S ((r : ℂ) * u)) := fun u hu => by
    have hmem : (r : ℂ) * u ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hu, mul_one]; exact hr_lt
    refine (Complex.hasSum_taylorSeries_on_ball hS_diff hmem).congr_fun fun k => ?_
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_pow, ← hb_eq_A k]; dsimp only [b_seq]; ring
  have hb_summable : Summable (fun k : ℕ => ‖(A_p k).eval z * (r : ℂ) ^ k‖) := by
    let r' : ℝ := (r + R₀) / 2
    have hr'_pos : 0 < r' := by dsimp [r']; linarith
    have hr'_mem : (r' : ℂ) ∈ ball (0 : ℂ) R₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; dsimp [r']; linarith
    obtain ⟨M, hM⟩ := (Complex.hasSum_taylorSeries_on_ball hS_diff hr'_mem).summable.norm.tendsto_atTop_zero.bddAbove_range
    refine ((summable_geometric_of_lt_one (div_nonneg hr_pos.le hr'_pos.le)
      ((div_lt_one hr'_pos).mpr (by dsimp [r']; linarith))).mul_left (max M 1)).of_norm_bounded fun k => ?_
    rw [norm_norm]
    have hM_k : ‖(A_p k).eval z‖ * r' ^ k ≤ max M 1 := by
      have h1 := hM (Set.mem_range_self k)
      have heq_t : ‖(k.factorial : ℂ)⁻¹ • ((r' : ℂ) - 0) ^ k • iteratedDeriv k S 0‖ = ‖(A_p k).eval z‖ * r' ^ k := by
        rw [sub_zero, smul_eq_mul, smul_eq_mul, ← hb_eq_A k]; dsimp only [b_seq]
        rw [show (k.factorial : ℂ)⁻¹ * ((r' : ℂ) ^ k * iteratedDeriv k S 0) = ((k.factorial : ℂ)⁻¹ * iteratedDeriv k S 0) * (r' : ℂ) ^ k by ring,
          norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]
      exact (heq_t ▸ h1).trans (le_max_left _ _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hrr : r ^ k = r' ^ k * (r / r') ^ k := by rw [← mul_pow, mul_div_cancel₀ _ hr'_pos.ne']
    calc ‖(A_p k).eval z‖ * r ^ k = (‖(A_p k).eval z‖ * r' ^ k) * (r / r') ^ k := by rw [hrr, mul_assoc]
      _ ≤ max M 1 * (r / r') ^ k := mul_le_mul_of_nonneg_right hM_k (by positivity)
  have henergy := circle_power_series_energy hb_summable hS_sum
  have havg : Real.circleAverage (fun u => ‖S ((r : ℂ) * u)‖ ^ 2) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖g ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ := by
    rw [Real.circleAverage, smul_eq_mul]; congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp [circleMap, ← norm_pow, hS_sq]
  rw [havg] at henergy
  exact henergy.congr_fun fun k => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]

set_option maxHeartbeats 1600000 in
private lemma mobius_Phi_lip {n : ℕ} (hn : 3 ≤ n) {R₀ R_coeff R_w : ℝ} (hR₀_pos : 0 < R₀) (hRw_pos : 0 ≤ R_w)
    (a : ℂ → Fin (n - 1) → ℂ) (ha_bd : ∀ β ∈ closedBall (0 : ℂ) R₀, ‖a β‖ ≤ R_coeff)
    (ha_deriv_cb : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ k : Fin (n - 1), HasDerivAt (fun w => a w k) (remCoeffs (a β) k) β)
    (w_flow : ℂ → ℂ → ℝ → ℂ)
    (hw_prop : ∀ {β : ℂ}, β ∈ closedBall (0 : ℂ) R₀ → ∀ z : ℂ,
      w_flow β z 0 = z ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (w_flow β z)
        (β * (quotPoly n (polyOf (a ((t : ℂ) * β)))).eval (clampC (R_w + 1) (w_flow β z t))) (Icc 0 1) t) :
    ∃ (C_z C_β : ℝ), 0 ≤ C_z ∧ 0 ≤ C_β ∧
      (∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z₁ z₂ : ℂ, ‖w_flow β z₁ 1 - w_flow β z₂ 1‖ ≤ C_z * ‖z₁ - z₂‖) ∧
      (∀ β₁ ∈ closedBall (0 : ℂ) R₀, ∀ β₂ ∈ closedBall (0 : ℂ) R₀, ∀ z : ℂ,
        ‖w_flow β₁ z 1 - w_flow β₂ z 1‖ ≤ C_β * ‖β₁ - β₂‖) := by
  let R_q : ℝ := R_w + 1; have hRq_pos : 0 < R_q := by positivity
  let K_box : Set ((Fin (n - 1) → ℂ) × ℂ) := closedBall 0 R_coeff ×ˢ closedBall 0 R_q
  let f_eval : ((Fin (n - 1) → ℂ) × ℂ) → ℂ := fun p => (quotPoly n (polyOf p.1)).eval p.2
  have hf_cd : ContDiff ℂ 2 f_eval := contDiff_quotPoly_eval (by omega)
  have hK_cpt : IsCompact K_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K_q, hK_q⟩ := hK_cpt.exists_bound_of_continuousOn (hf_cd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M_q, hM_q⟩ := hK_cpt.exists_bound_of_continuousOn hf_cd.continuous.continuousOn
  let L_vf : ℝ≥0 := ⟨2 * R₀ * max K_q 0 + 1, by positivity⟩
  have hL_vf_pos : 0 < (L_vf : ℝ) := by change 0 < 2 * R₀ * max K_q 0 + 1; positivity
  have htβ_cb : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → ∀ {β : ℂ}, ‖β‖ ≤ R₀ → (t : ℂ) * β ∈ closedBall 0 R₀ := fun {t} ht {β} hβ => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg β)).trans (by linarith)
  have hvf_lip : ∀ {β : ℂ}, β ∈ closedBall (0 : ℂ) R₀ → ∀ t ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith L_vf (fun w => β * f_eval (a ((t : ℂ) * β), clampC R_q w)) univ := fun {β} hβ t ht =>
    src_vf_lipschitz_w (by omega) R₀ R_coeff R_q K_q hR₀_pos.le hRq_pos.le hK_q (mem_closedBall_zero_iff.mp hβ)
      (mem_closedBall_zero_iff.mpr (ha_bd _ (htβ_cb ht (mem_closedBall_zero_iff.mp hβ))))
  have hIco_nhds : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := fun ht =>
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, ht.2, fun u hu => ⟨le_trans ht.1 hu.2, le_of_lt hu.1⟩⟩
  have hPhi_lip_z : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z₁ z₂ : ℂ,
      ‖w_flow β z₁ 1 - w_flow β z₂ 1‖ ≤ Real.exp (L_vf : ℝ) * ‖z₁ - z₂‖ := fun β hβ z₁ z₂ => by
    have hp1 := hw_prop hβ z₁; have hp2 := hw_prop hβ z₂
    have hdist := dist_le_of_approx_trajectories_ODE_of_mem (εf := 0) (εg := 0) (hvf_lip hβ)
      (fun t ht => (hp1.2 t ht).continuousWithinAt) (fun t ht => (hp1.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
      (fun _ _ => (dist_self _).le) (fun _ _ => trivial)
      (fun t ht => (hp2.2 t ht).continuousWithinAt) (fun t ht => (hp2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
      (fun _ _ => (dist_self _).le) (fun _ _ => trivial) (by rw [hp1.1, hp2.1, dist_eq_norm])
    have h1 := hdist 1 (right_mem_Icc.mpr zero_le_one)
    rw [gronwallBound_of_K_ne_0 hL_vf_pos.ne'] at h1
    dsimp only at h1
    rw [sub_zero, mul_one, zero_add, zero_div, zero_mul, add_zero, dist_eq_norm, mul_comm] at h1
    exact h1
  obtain ⟨L_rem, hL_rem⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).exists_bound_of_continuousOn
    ((differentiable_remCoeffs (by omega)).continuous.continuousOn)
  have ha_lip_cb : ∀ β₁ ∈ closedBall (0 : ℂ) R₀, ∀ β₂ ∈ closedBall (0 : ℂ) R₀,
      ‖a β₁ - a β₂‖ ≤ max L_rem 0 * ‖β₁ - β₂‖ := fun β₁ _ β₂ _ => by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))]; intro k
    have hd_k : ∀ w ∈ closedBall (0 : ℂ) R₀,
        HasFDerivWithinAt (fun u => a u k) (((remCoeffs (a w) k) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (closedBall 0 R₀) w :=
      fun w hw => (((ha_deriv_cb w hw k).hasFDerivAt.congr_fderiv (by ext z; simp [smul_eq_mul])).restrictScalars ℝ).hasFDerivWithinAt
    have hbd_k : ∀ w ∈ closedBall (0 : ℂ) R₀, ‖(((remCoeffs (a w) k) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)‖ ≤ max L_rem 0 := fun w hw => by
      change ‖(remCoeffs (a w) k) • ContinuousLinearMap.id ℂ ℂ‖ ≤ _; rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact ((norm_le_pi_norm (remCoeffs (a w)) k).trans (hL_rem (a w) (mem_closedBall_zero_iff.mpr (ha_bd w hw)))).trans (le_max_left _ _)
    simpa [sub_eq_add_neg] using (convex_closedBall (0 : ℂ) R₀).norm_image_sub_le_of_norm_hasFDerivWithin_le hd_k hbd_k ‹_› ‹_›
  let C_Φβ : ℝ := (max M_q 0 + R₀ * max K_q 0 * max L_rem 0) / (L_vf : ℝ) * (Real.exp (L_vf : ℝ) - 1)
  have hC_Φβ_nn : 0 ≤ C_Φβ := by have : 0 ≤ Real.exp (L_vf : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp hL_vf_pos.le); positivity
  refine ⟨Real.exp (L_vf : ℝ), C_Φβ, (Real.exp_pos _).le, hC_Φβ_nn, hPhi_lip_z, fun β₁ hβ₁ β₂ hβ₂ z => ?_⟩
  have hβ₁_n := mem_closedBall_zero_iff.mp hβ₁; have hβ₂_n := mem_closedBall_zero_iff.mp hβ₂
  have hp1 := hw_prop hβ₁ z; have hp2 := hw_prop hβ₂ z
  let eps : ℝ := (max M_q 0 + R₀ * max K_q 0 * max L_rem 0) * ‖β₁ - β₂‖
  have herr : ∀ t ∈ Ico (0 : ℝ) 1,
      dist (β₂ * f_eval (a ((t : ℂ) * β₂), clampC R_q (w_flow β₂ z t)))
           (β₁ * f_eval (a ((t : ℂ) * β₁), clampC R_q (w_flow β₂ z t))) ≤ eps := fun t ht => by
    let wc := clampC R_q (w_flow β₂ z t)
    have hwc_mem : wc ∈ closedBall (0 : ℂ) R_q := mem_closedBall_zero_iff.mpr (norm_clampC_le hRq_pos.le _)
    have ha1_mem : a ((t : ℂ) * β₁) ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff := mem_closedBall_zero_iff.mpr (ha_bd _ (htβ_cb ht hβ₁_n))
    have ha2_mem : a ((t : ℂ) * β₂) ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff := mem_closedBall_zero_iff.mpr (ha_bd _ (htβ_cb ht hβ₂_n))
    have hm_le : ‖f_eval (a ((t : ℂ) * β₂), wc)‖ ≤ max M_q 0 := (hM_q _ ⟨ha2_mem, hwc_mem⟩).trans (le_max_left _ _)
    have hf_diff_a : ‖f_eval (a ((t : ℂ) * β₂), wc) - f_eval (a ((t : ℂ) * β₁), wc)‖ ≤ max K_q 0 * ‖a ((t : ℂ) * β₂) - a ((t : ℂ) * β₁)‖ := by
      let p₁ : (Fin (n - 1) → ℂ) × ℂ := (a ((t : ℂ) * β₁), wc)
      let p₂ : (Fin (n - 1) → ℂ) × ℂ := (a ((t : ℂ) * β₂), wc)
      have hK_conv : Convex ℝ K_box := (convex_closedBall (0 : Fin (n - 1) → ℂ) R_coeff).prod (convex_closedBall (0 : ℂ) R_q)
      have hdf : ∀ p ∈ K_box, HasFDerivWithinAt f_eval ((fderiv ℂ f_eval p).restrictScalars ℝ) K_box p := fun p _ =>
        (((hf_cd.differentiable (by simp)) p).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
      have hbd : ∀ p ∈ K_box, ‖(fderiv ℂ f_eval p).restrictScalars ℝ‖ ≤ max K_q 0 := fun p hp =>
        (hK_q p hp).trans (le_max_left _ _)
      have hmv := hK_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f_eval) hdf hbd
        (⟨ha1_mem, hwc_mem⟩ : p₁ ∈ K_box) (⟨ha2_mem, hwc_mem⟩ : p₂ ∈ K_box)
      have hp_norm : ‖p₂ - p₁‖ = ‖a ((t : ℂ) * β₂) - a ((t : ℂ) * β₁)‖ := by
        rw [Prod.norm_def]; simp [p₁, p₂]
      exact hp_norm ▸ hmv
    have ha_t_diff : ‖a ((t : ℂ) * β₂) - a ((t : ℂ) * β₁)‖ ≤ max L_rem 0 * ‖β₁ - β₂‖ := by
      calc ‖a ((t : ℂ) * β₂) - a ((t : ℂ) * β₁)‖
          ≤ max L_rem 0 * ‖(t : ℂ) * β₂ - (t : ℂ) * β₁‖ := ha_lip_cb _ (htβ_cb ht hβ₂_n) _ (htβ_cb ht hβ₁_n)
        _ = max L_rem 0 * (t * ‖β₂ - β₁‖) := by rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        _ ≤ max L_rem 0 * (1 * ‖β₁ - β₂‖) := by rw [norm_sub_rev]; gcongr; exact ht.2.le
        _ = max L_rem 0 * ‖β₁ - β₂‖ := by ring
    rw [dist_eq_norm]
    calc ‖β₂ * f_eval (a ((t : ℂ) * β₂), wc) - β₁ * f_eval (a ((t : ℂ) * β₁), wc)‖
        = ‖(β₂ - β₁) * f_eval (a ((t : ℂ) * β₂), wc) + β₁ * (f_eval (a ((t : ℂ) * β₂), wc) - f_eval (a ((t : ℂ) * β₁), wc))‖ := by ring_nf
      _ ≤ ‖β₂ - β₁‖ * ‖f_eval (a ((t : ℂ) * β₂), wc)‖ + ‖β₁‖ * ‖f_eval (a ((t : ℂ) * β₂), wc) - f_eval (a ((t : ℂ) * β₁), wc)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖β₁ - β₂‖ * max M_q 0 + R₀ * (max K_q 0 * (max L_rem 0 * ‖β₁ - β₂‖)) := by
          rw [norm_sub_rev β₂ β₁]; exact add_le_add (mul_le_mul_of_nonneg_left hm_le (norm_nonneg _))
            (mul_le_mul hβ₁_n (hf_diff_a.trans (mul_le_mul_of_nonneg_left ha_t_diff (le_max_right _ _))) (norm_nonneg _) hR₀_pos.le)
      _ = eps := by dsimp [eps]; ring
  have h1 := (dist_le_of_approx_trajectories_ODE_of_mem (εf := 0) (εg := eps) (hvf_lip hβ₁)
    (fun t ht => (hp1.2 t ht).continuousWithinAt) (fun t ht => (hp1.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
    (fun _ _ => (dist_self _).le) (fun _ _ => trivial)
    (fun t ht => (hp2.2 t ht).continuousWithinAt) (fun t ht => (hp2.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hIco_nhds ht))
    herr (fun _ _ => trivial) (by rw [hp1.1, hp2.1, dist_self])) 1 (right_mem_Icc.mpr zero_le_one)
  rw [gronwallBound_of_K_ne_0 hL_vf_pos.ne'] at h1
  dsimp only at h1
  rw [sub_zero, zero_mul, zero_add, mul_one, dist_eq_norm] at h1
  simpa only [C_Φβ, eps, mul_assoc, div_mul_eq_mul_div, mul_div_assoc] using h1.trans_eq (by dsimp [eps, C_Φβ]; ring)

private lemma mobius_Phi_derivs {n : ℕ} (hn : 3 ≤ n) (Q : ℂ[X])
    (hQcv : ∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {R₀ s C_z C_β : ℝ} (hR₀_pos : 0 < R₀) (hs_gt1 : 1 < s) (hRs : R₀ * s < 1) (hCz_nn : 0 ≤ C_z) (hCβ_nn : 0 ≤ C_β)
    (a : ℂ → Fin (n - 1) → ℂ) (ha_diff : DifferentiableOn ℂ a (ball 0 R₀)) (ha_cont : ContinuousOn a (closedBall 0 R₀))
    (ha_deriv_cb : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ k : Fin (n - 1), HasDerivAt (fun w => a w k) (remCoeffs (a β) k) β)
    (hcrit_w : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ y : ℂ, (polyOf (a β)).derivative.IsRoot y →
      ∃ z : ℂ, Q.derivative.IsRoot z ∧ (polyOf (a β)).eval y = Q.eval z / (1 - β * Q.eval z))
    (Φ : ℂ → ℂ → ℂ)
    (hΦ_eval : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z : ℂ, ‖Q.eval z‖ < s → (polyOf (a β)).eval (Φ β z) = Q.eval z / (1 - β * Q.eval z))
    (hΦ_zero : ∀ z : ℂ, ‖Q.eval z‖ < s → Φ 0 z = z)
    (hPhi_lip_z : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z₁ z₂ : ℂ, ‖Φ β z₁ - Φ β z₂‖ ≤ C_z * ‖z₁ - z₂‖)
    (hPhi_lip_beta : ∀ β₁ ∈ closedBall (0 : ℂ) R₀, ∀ β₂ ∈ closedBall (0 : ℂ) R₀, ∀ z : ℂ, ‖Φ β₁ z - Φ β₂ z‖ ≤ C_β * ‖β₁ - β₂‖) :
    let U_ext : Set ℂ := {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}
    (∀ β ∈ ball (0 : ℂ) R₀, ∀ z ∈ U_ext, DifferentiableAt ℂ (Φ β) z) ∧
    ContinuousOn (fun p : ℂ × ℂ => deriv (Φ p.1) p.2) (ball (0 : ℂ) R₀ ×ˢ U_ext) ∧
    (∀ z ∈ U_ext, ∀ β₀ ∈ ball (0 : ℂ) R₀, HasDerivAt (fun β => Φ β z) ((quotPoly n (polyOf (a β₀))).eval (Φ β₀ z)) β₀) ∧
    (∀ z ∈ U_ext, DifferentiableOn ℂ (fun β => Φ β z) (ball 0 R₀)) ∧
    (∀ z ∈ U_ext, DifferentiableOn ℂ (fun β => deriv (Φ β) z) (ball 0 R₀)) ∧
    (∀ z ∈ U_ext, ∀ β ∈ ball (0 : ℂ) R₀, deriv (Φ β) z ≠ 0) ∧
    (∀ z ∈ U_ext, deriv (Φ 0) z = 1) := by
  intro U_ext
  have hU_open : IsOpen U_ext := isOpen_Ioo.preimage Q.continuous.norm
  have hQ_den_ne : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z ∈ U_ext, 1 - β * Q.eval z ≠ 0 := fun β hβ z hz h0 => by
    have h1 : (1 : ℂ) = β * Q.eval z := sub_eq_zero.mp h0
    have hprod : ‖β * Q.eval z‖ < R₀ * s := by
      rw [norm_mul]; by_cases hβ0 : ‖β‖ = 0
      · rw [hβ0, zero_mul]; exact mul_pos hR₀_pos (by linarith)
      · exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hβ) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hz.2 hR₀_pos)
    rw [← h1, norm_one] at hprod; linarith
  have hF_deriv_ne : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z ∈ U_ext, (polyOf (a β)).derivative.eval (Φ β z) ≠ 0 := fun β hβ z hz hd0 => by
    obtain ⟨c, hc_root, hc_eq⟩ := hcrit_w β hβ (Φ β z) hd0
    rw [hΦ_eval β hβ z hz.2] at hc_eq
    have hden2 : 1 - β * Q.eval c ≠ 0 := fun h0 => by
      have h1 : (1 : ℂ) = β * Q.eval c := sub_eq_zero.mp h0
      have hprod : ‖β * Q.eval c‖ ≤ R₀ := by
        rw [norm_mul]; exact (mul_le_mul (mem_closedBall_zero_iff.mp hβ) (hQcv c hc_root) (norm_nonneg _) hR₀_pos.le).trans_eq (mul_one _)
      rw [← h1, norm_one] at hprod; nlinarith [hR₀_pos, hs_gt1, hRs]
    have hcross := (div_eq_div_iff (hQ_den_ne β hβ z hz) hden2).mp hc_eq
    have hQz_eq : Q.eval z = Q.eval c := by linear_combination hcross
    linarith [hz.1, hQz_eq ▸ hQcv c hc_root]
  have hQ_deriv_ne : ∀ z ∈ U_ext, Q.derivative.eval z ≠ 0 := fun z hz hd0 => by linarith [hQcv z hd0, hz.1]
  have hPhi_z_deriv : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z ∈ U_ext,
      HasDerivAt (Φ β) (Q.derivative.eval z / ((1 - β * Q.eval z) ^ 2 * (polyOf (a β)).derivative.eval (Φ β z))) z := by
    intro β hβ z₀ hz₀
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
    let D_z : ℂ := -(Q.derivative.eval z₀ / (1 - β * Q.eval z₀) ^ 2)
    let D_w : ℂ := (polyOf (a β)).derivative.eval (Φ β z₀)
    have hden₀ : 1 - β * Q.eval z₀ ≠ 0 := hQ_den_ne β hβ z₀ hz₀
    have hH_fd : HasFDerivAt (fun p : ℂ × ℂ => (polyOf (a β)).eval p.2 - Q.eval p.1 / (1 - β * Q.eval p.1))
        (D_z • ContinuousLinearMap.fst ℂ ℂ ℂ + D_w • ContinuousLinearMap.snd ℂ ℂ ℂ) (z₀, Φ β z₀) := by
      have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) (z₀, Φ β z₀) := hasFDerivAt_fst
      have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ ℂ) (z₀, Φ β z₀) := hasFDerivAt_snd
      have hp_deriv : HasDerivAt (fun w : ℂ => (polyOf (a β)).eval w) D_w (Φ β z₀) := (polyOf (a β)).hasDerivAt (Φ β z₀)
      have h1' := HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (z₀, Φ β z₀) hp_deriv hsnd
      have h1 : HasFDerivAt (fun p : ℂ × ℂ => (polyOf (a β)).eval p.2) (D_w • ContinuousLinearMap.snd ℂ ℂ ℂ) (z₀, Φ β z₀) := h1'
      have hM_deriv : HasDerivAt (fun z => Q.eval z / (1 - β * Q.eval z)) (Q.derivative.eval z₀ / (1 - β * Q.eval z₀) ^ 2) z₀ :=
        ((Q.hasDerivAt z₀).div (((Q.hasDerivAt z₀).const_mul β).const_sub 1) hden₀).congr_deriv (by field_simp [hden₀]; ring)
      have h2' := HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (z₀, Φ β z₀) hM_deriv hfst
      have h2 : HasFDerivAt (fun p : ℂ × ℂ => Q.eval p.1 / (1 - β * Q.eval p.1))
          ((Q.derivative.eval z₀ / (1 - β * Q.eval z₀) ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) (z₀, Φ β z₀) := h2'
      exact (h1.sub h2).congr_fderiv (by ext ⟨dz, dw⟩ <;> simp [D_z, smul_eq_mul])
    have hDw_ne : D_w ≠ 0 := hF_deriv_ne β hβ z₀ hz₀
    exact (implicit_hasDerivAt_of_zero_lipschitz
      (H := fun z w => (polyOf (a β)).eval w - Q.eval z / (1 - β * Q.eval z))
      (y := Φ β) (x₀ := z₀) (D_x := D_z) (D_y := D_w)
      hDw_ne hH_fd hδ_pos hCz_nn
      (fun z _ => hPhi_lip_z β hβ z z₀)
      (fun z hz => by rw [hΦ_eval β hβ z (hδ_sub hz).2, sub_self])).congr_deriv
      (by dsimp only [D_z, D_w]; rw [neg_neg, div_div])
  have hPhi_beta_deriv : ∀ z ∈ U_ext, ∀ β₀ ∈ ball (0 : ℂ) R₀,
      HasDerivAt (fun β => Φ β z) ((quotPoly n (polyOf (a β₀))).eval (Φ β₀ z)) β₀ := by
    intro z hz β₀ hβ₀
    rw [mem_ball_zero_iff] at hβ₀
    let δ : ℝ := R₀ - ‖β₀‖; have hδ_pos : 0 < δ := sub_pos.mpr hβ₀
    have hδ_sub : ball β₀ δ ⊆ closedBall (0 : ℂ) R₀ := fun β hβ => by
      rw [mem_ball, Complex.dist_eq] at hβ; rw [mem_closedBall_zero_iff]
      calc ‖β‖ = ‖(β - β₀) + β₀‖ := by ring_nf
        _ ≤ ‖β - β₀‖ + ‖β₀‖ := norm_add_le _ _
        _ ≤ R₀ := by dsimp only [δ] at hβ; linarith [hβ.le]
    have hβ₀_cb : β₀ ∈ closedBall (0 : ℂ) R₀ := ball_subset_closedBall (mem_ball_zero_iff.mpr hβ₀)
    let w₀ : ℂ := Φ β₀ z; let D_w : ℂ := (polyOf (a β₀)).derivative.eval w₀
    have hDw_ne : D_w ≠ 0 := hF_deriv_ne β₀ hβ₀_cb z hz
    have hden₀ : 1 - β₀ * Q.eval z ≠ 0 := hQ_den_ne β₀ hβ₀_cb z hz
    let rem_sum : ℂ := ∑ k : Fin (n - 1), remCoeffs (a β₀) k * w₀ ^ (k : ℕ)
    let D_β : ℂ := rem_sum - (Q.eval z / (1 - β₀ * Q.eval z)) ^ 2
    have hH_fd : HasFDerivAt (fun p : ℂ × ℂ => (polyOf (a p.1)).eval p.2 - Q.eval z / (1 - p.1 * Q.eval z))
        (D_β • ContinuousLinearMap.fst ℂ ℂ ℂ + D_w • ContinuousLinearMap.snd ℂ ℂ ℂ) (β₀, w₀) := by
      have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ ℂ) (β₀, w₀) := hasFDerivAt_fst
      have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ ℂ) (β₀, w₀) := hasFDerivAt_snd
      have ha_fd := fun k => HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (β₀, w₀) (ha_deriv_cb β₀ hβ₀_cb k) hfst
      have hpoly_fd := hasFDerivAt_polyOf_eval_gen (fun p : ℂ × ℂ => a p.1) Prod.snd (β₀, w₀)
        (fun k => (remCoeffs (a β₀) k) • ContinuousLinearMap.fst ℂ ℂ ℂ)
        (ContinuousLinearMap.snd ℂ ℂ ℂ)
        ha_fd
        hsnd
      have hM_deriv : HasDerivAt (fun β => Q.eval z / (1 - β * Q.eval z)) ((Q.eval z / (1 - β₀ * Q.eval z)) ^ 2) β₀ :=
        ((hasDerivAt_const β₀ (Q.eval z)).div (by simpa using (((hasDerivAt_id β₀).mul_const (Q.eval z)).const_sub (1 : ℂ))) hden₀).congr_deriv (by field_simp [hden₀]; ring)
      have hM_fd' := HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (β₀, w₀) hM_deriv hfst
      have hM_fd : HasFDerivAt (fun p : ℂ × ℂ => Q.eval z / (1 - p.1 * Q.eval z))
          (((Q.eval z / (1 - β₀ * Q.eval z)) ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) (β₀, w₀) := hM_fd'
      exact (hpoly_fd.sub hM_fd).congr_fderiv (by ext ⟨dβ, dw⟩ <;> simp [rem_sum, D_β, D_w, smul_eq_mul, Finset.sum_mul] <;> ring)
    refine (implicit_hasDerivAt_of_zero_lipschitz
      (H := fun β w => (polyOf (a β)).eval w - Q.eval z / (1 - β * Q.eval z))
      (y := fun β => Φ β z) (x₀ := β₀) (D_x := D_β) (D_y := D_w)
      hDw_ne hH_fd hδ_pos hCβ_nn
      (fun β hβ => hPhi_lip_beta β (hδ_sub hβ) β₀ hβ₀_cb z)
      (fun β hβ => by rw [hΦ_eval β (hδ_sub hβ) z hz.2, sub_self])).congr_deriv ?_
    obtain ⟨_, hq_id, hrem_eq⟩ := quotPoly_eq_quotPolyRec (by omega : 2 ≤ n) (a β₀)
    have hev_id := congrArg (fun p : ℂ[X] => p.eval w₀) hq_id
    simp only [eval_pow, eval_add, eval_mul] at hev_id
    have hDb : -D_β = D_w * (quotPoly n (polyOf (a β₀))).eval w₀ := by
      have hw_ev : (polyOf (a β₀)).eval w₀ = Q.eval z / (1 - β₀ * Q.eval z) := hΦ_eval β₀ hβ₀_cb z hz.2
      dsimp only [D_β, D_w]
      rw [show rem_sum = (polyOf (a β₀) ^ 2 %ₘ monicDeriv n (polyOf (a β₀))).eval w₀ from (hrem_eq w₀).symm,
        ← hw_ev, hev_id]
      ring
    change -D_β / D_w = (quotPoly n (polyOf (a β₀))).eval w₀
    rw [hDb, mul_div_cancel_left₀ _ hDw_ne]
  have hPhi_joint_cont : ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (closedBall (0 : ℂ) R₀ ×ˢ univ) := by
    rw [Metric.continuousOn_iff]; intro ⟨β₀, z₀⟩ hmem ε hε
    let L_tot : ℝ := 2 * max C_z C_β + 1; have hL_tot_pos : 0 < L_tot := by positivity
    refine ⟨ε / L_tot, div_pos hε hL_tot_pos, fun ⟨β, z⟩ hmem' hdist => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist; simp only [Complex.dist_eq] at hdist ⊢
    calc ‖Φ β z - Φ β₀ z₀‖ = ‖(Φ β z - Φ β z₀) + (Φ β z₀ - Φ β₀ z₀)‖ := by ring_nf
      _ ≤ ‖Φ β z - Φ β z₀‖ + ‖Φ β z₀ - Φ β₀ z₀‖ := norm_add_le _ _
      _ ≤ C_z * ‖z - z₀‖ + C_β * ‖β - β₀‖ := add_le_add (hPhi_lip_z β hmem'.1 z z₀) (hPhi_lip_beta β hmem'.1 β₀ hmem.1 z₀)
      _ ≤ max C_z C_β * (ε / L_tot) + max C_z C_β * (ε / L_tot) :=
          add_le_add (mul_le_mul (le_max_left _ _) hdist.2.le (norm_nonneg _) (by positivity))
            (mul_le_mul (le_max_right _ _) hdist.1.le (norm_nonneg _) (by positivity))
      _ = (2 * max C_z C_β) * (ε / L_tot) := by ring
      _ < L_tot * (ε / L_tot) := mul_lt_mul_of_pos_right (by change 2 * max C_z C_β < 2 * max C_z C_β + 1; linarith) (div_pos hε hL_tot_pos)
      _ = ε := mul_div_cancel₀ _ hL_tot_pos.ne'
  have hderiv_Phi_eq : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z ∈ U_ext,
      deriv (Φ β) z = Q.derivative.eval z / ((1 - β * Q.eval z) ^ 2 * (polyOf (a β)).derivative.eval (Φ β z)) :=
    fun β hβ z hz => (hPhi_z_deriv β hβ z hz).deriv
  have hF_deriv_eval_eq : ∀ β w : ℂ, (polyOf (a β)).derivative.eval w =
      ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℂ) * (polyOf (a β)).coeff (r + 1) * w ^ r := fun β w => by
    have hder_nd : (polyOf (a β)).derivative.natDegree = n - 1 :=
      natDegree_derivative_of_monic (by omega : 2 ≤ n) (monic_polyOf (by omega : 2 ≤ n) (a β)) (natDegree_polyOf (by omega : 2 ≤ n) (a β))
    rw [eval_eq_sum_range, hder_nd, show n - 1 + 1 = n by omega]
    exact Finset.sum_congr rfl fun r _ => by rw [coeff_derivative]; push_cast; ring
  have hPhi_beta_diff : ∀ z ∈ U_ext, DifferentiableOn ℂ (fun β => Φ β z) (ball 0 R₀) :=
    fun z hz β hβ => (hPhi_beta_deriv z hz β hβ).differentiableAt.differentiableWithinAt
  have hF_deriv_joint_cont : ContinuousOn (fun p : ℂ × ℂ => (polyOf (a p.1)).derivative.eval (Φ p.1 p.2)) (ball (0 : ℂ) R₀ ×ˢ U_ext) := by
    rw [show (fun p : ℂ × ℂ => (polyOf (a p.1)).derivative.eval (Φ p.1 p.2)) =
      fun p => ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℂ) * (polyOf (a p.1)).coeff (r + 1) * (Φ p.1 p.2) ^ r from by ext ⟨β, z⟩; exact hF_deriv_eval_eq β (Φ β z)]
    exact continuousOn_finsetSum _ fun r _ => (continuousOn_const.mul ((contDiff_polyOf_coeff (by omega : 2 ≤ n) (r + 1)).continuous.continuousOn.comp
      (ha_cont.comp continuous_fst.continuousOn fun p hp => ball_subset_closedBall hp.1) (mapsTo_univ _ _))).mul
      ((hPhi_joint_cont.mono (Set.prod_mono ball_subset_closedBall (subset_univ _))).pow r)
  have hderiv_Phi_joint_cont : ContinuousOn (fun p : ℂ × ℂ => deriv (Φ p.1) p.2) (ball (0 : ℂ) R₀ ×ˢ U_ext) :=
    ContinuousOn.congr ((Q.derivative.continuous.continuousOn.comp continuous_snd.continuousOn (mapsTo_univ _ _)).div
      (((continuousOn_const.sub (continuous_fst.continuousOn.mul (Q.continuous.continuousOn.comp continuous_snd.continuousOn (mapsTo_univ _ _)))).pow 2).mul hF_deriv_joint_cont)
      fun ⟨β, z⟩ hp => mul_ne_zero (pow_ne_zero 2 (hQ_den_ne β (ball_subset_closedBall hp.1) z hp.2)) (hF_deriv_ne β (ball_subset_closedBall hp.1) z hp.2))
      fun ⟨β, z⟩ hp => hderiv_Phi_eq β (ball_subset_closedBall hp.1) z hp.2
  have hderiv_Phi_beta_diff : ∀ z ∈ U_ext, DifferentiableOn ℂ (fun β => deriv (Φ β) z) (ball 0 R₀) := fun z hz => by
    have hF_diff : DifferentiableOn ℂ (fun β => (polyOf (a β)).derivative.eval (Φ β z)) (ball 0 R₀) := by
      rw [show (fun β => (polyOf (a β)).derivative.eval (Φ β z)) =
        fun β => ∑ r ∈ Finset.range n, ((r + 1 : ℕ) : ℂ) * (polyOf (a β)).coeff (r + 1) * (Φ β z) ^ r from by ext β; exact hF_deriv_eval_eq β (Φ β z)]
      exact DifferentiableOn.fun_sum fun r _ => (differentiableOn_const _ |>.mul (((contDiff_polyOf_coeff (by omega : 2 ≤ n) (r + 1)).differentiable (by simp)).comp_differentiableOn ha_diff)).mul ((hPhi_beta_diff z hz).pow r)
    exact ((differentiableOn_const _).div (((differentiable_const _ |>.sub (differentiable_id.mul_const _)).pow 2).differentiableOn.mul hF_diff)
      fun β hβ => mul_ne_zero (pow_ne_zero 2 (hQ_den_ne β (ball_subset_closedBall hβ) z hz)) (hF_deriv_ne β (ball_subset_closedBall hβ) z hz)).congr
      fun β hβ => hderiv_Phi_eq β (ball_subset_closedBall hβ) z hz
  exact ⟨fun β hβ z hz => (hPhi_z_deriv β (ball_subset_closedBall hβ) z hz).differentiableAt, hderiv_Phi_joint_cont,
    hPhi_beta_deriv, hPhi_beta_diff, hderiv_Phi_beta_diff,
    fun z hz β hβ => by rw [hderiv_Phi_eq β (ball_subset_closedBall hβ) z hz]; exact div_ne_zero (hQ_deriv_ne z hz) (mul_ne_zero (pow_ne_zero 2 (hQ_den_ne β (ball_subset_closedBall hβ) z hz)) (hF_deriv_ne β (ball_subset_closedBall hβ) z hz)),
    fun z hz => by rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw => hΦ_zero w hw.2), deriv_id'']⟩

private lemma mobius_taylor_coeffs {n : ℕ} (hn : 3 ≤ n) (Q : ℂ[X])
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0)
    {R₀ s R_w : ℝ} (hR₀_pos : 0 < R₀)
    (a : ℂ → Fin (n - 1) → ℂ) (ha0 : a 0 = coeffsOf n Q)
    (ha_diff : DifferentiableOn ℂ a (ball 0 R₀)) (Φ : ℂ → ℂ → ℂ)
    (hΦ_bd : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z : ℂ, ‖Q.eval z‖ < s → ‖Φ β z‖ ≤ R_w)
    (hΦ_zero : ∀ z : ℂ, ‖Q.eval z‖ < s → Φ 0 z = z)
    (hPhi_beta_deriv : ∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}, ∀ β₀ ∈ ball (0 : ℂ) R₀,
      HasDerivAt (fun β => Φ β z) ((quotPoly n (polyOf (a β₀))).eval (Φ β₀ z)) β₀)
    (hPhi_beta_diff : ∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}, DifferentiableOn ℂ (fun β => Φ β z) (ball 0 R₀))
    (hderiv_Phi_beta_diff : ∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}, DifferentiableOn ℂ (fun β => deriv (Φ β) z) (ball 0 R₀))
    (hderiv_Phi_ne : ∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}, ∀ β ∈ ball (0 : ℂ) R₀, deriv (Φ β) z ≠ 0)
    (hderiv_Phi_zero : ∀ z ∈ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}, deriv (Φ 0) z = 1) :
    ∃ A_poly : ℕ → ℂ[X],
      A_poly 0 = 1 ∧
      A_poly 1 = C (1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (Q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * Q.derivative))).derivative ∧
      (∀ k : ℕ, (A_poly k).natDegree ≤ n * k ∧ (A_poly k).coeff (n * k) = pochC ((1 + 1 / (n : ℂ)) / 2) k / (k.factorial : ℂ)) ∧
      (∀ {r : ℝ}, 0 < r → r < R₀ → ∀ z : ℂ, 1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s →
        HasSum (fun k : ℕ => ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k)
          ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
            ‖deriv (Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) z‖)) := by
  let U_ext : Set ℂ := {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}
  have hU_open : IsOpen U_ext := isOpen_Ioo.preimage Q.continuous.norm
  let q_coeff : ℕ → ℂ → ℂ := fun d β => (quotPoly n (polyOf (a β))).coeff d
  have hq_diff : ∀ d : ℕ, DifferentiableOn ℂ (q_coeff d) (ball 0 R₀) := fun d =>
    ((contDiff_quotPoly_coeff (by omega : 2 ≤ n) d).differentiable (by simp)).comp_differentiableOn ha_diff
  let c_q : ℕ → ℕ → ℂ := fun d i => (i.factorial : ℂ)⁻¹ * iteratedDeriv i (q_coeff d) 0
  let φ_p : ℕ → ℂ[X] := φ_polySeq n c_q
  let A_p : ℕ → ℂ[X] := A_polySeq φ_p
  have hφ_eval_id : ∀ z ∈ U_ext, ∀ k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun β => Φ β z) 0 = (φ_p k).eval z := fun z hz k => by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, hΦ_zero z hz.2]; simp [φ_p, φ_polySeq_zero]
      | succ k =>
        have hw_diff := hPhi_beta_diff z hz
        have hderiv_eq_ball : ∀ β ∈ ball (0 : ℂ) R₀,
            deriv (fun u => Φ u z) β = (n : ℂ)⁻¹ * (Φ β z) ^ (n + 1) + ∑ d ∈ Finset.range n, q_coeff d β * (Φ β z) ^ d := fun β hβ => by
          rw [(hPhi_beta_deriv z hz β hβ).deriv]; obtain ⟨hnd, hlead, hc_n⟩ := quotPoly_leading_coeffs (by omega : 2 ≤ n) (a β)
          rw [eval_eq_sum_range, Finset.sum_subset (Finset.range_mono (by omega : (quotPoly n (polyOf (a β))).natDegree + 1 ≤ n + 2))
            fun r _ hrn => by rw [Finset.mem_range] at hrn; rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul],
            Finset.sum_range_succ, Finset.sum_range_succ, hlead, hc_n, zero_mul, add_zero]
          ring
        have hsucc : iteratedDeriv (k + 1) (fun u => Φ u z) 0 =
            iteratedDeriv k (fun β => (n : ℂ)⁻¹ * (Φ β z) ^ (n + 1) + ∑ d ∈ Finset.range n, q_coeff d β * (Φ β z) ^ d) 0 := by
          rw [iteratedDeriv_succ']
          have hevq : deriv (fun u => Φ u z) =ᶠ[𝓝 0]
              (fun β => (n : ℂ)⁻¹ * (Φ β z) ^ (n + 1) + ∑ d ∈ Finset.range n, q_coeff d β * (Φ β z) ^ d) :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR₀_pos)) hderiv_eq_ball
          exact (hevq.iteratedDeriv k).self_of_nhds
        have hpow_cd : ∀ m : ℕ, ContDiffAt ℂ k (fun β => (Φ β z) ^ m) 0 := fun m =>
          ((hw_diff.pow m).analyticOnNhd isOpen_ball 0 (mem_ball_self hR₀_pos)).contDiffAt
        have hterm_cd : ∀ d ∈ Finset.range n, ContDiffAt ℂ k (fun β => q_coeff d β * (Φ β z) ^ d) 0 := fun d _ =>
          (((hq_diff d).analyticOnNhd isOpen_ball 0 (mem_ball_self hR₀_pos)).contDiffAt).mul (hpow_cd d)
        have hpow_eval : ∀ m j, j ≤ k → (j.factorial : ℂ)⁻¹ * iteratedDeriv j (fun β => (Φ β z) ^ m) 0 = (powSumPoly m φ_p j).eval z :=
          fun m j hj => iteratedDeriv_pow_at_zero hR₀_pos hw_diff m j (fun i hi => ih i (Nat.lt_succ_of_le (hi.trans hj)))
        have hsum_d : ∑ d ∈ Finset.range n, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun β => q_coeff d β * (Φ β z) ^ d) 0 =
            ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1),
              c_q d i * (powSumPoly d φ_p (k - i)).eval z :=
          Finset.sum_congr rfl fun d _ =>
            (iteratedDeriv_mul_at_zero (f := q_coeff d) (g := fun β => Φ β z ^ d) hR₀_pos (hq_diff d) (hw_diff.pow d) k).trans
              (Finset.sum_congr rfl fun i hi => by
                rw [Finset.mem_range] at hi; dsimp only [c_q]; rw [hpow_eval d (k - i) (by omega)])
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc, hsucc,
          iteratedDeriv_fun_add (contDiffAt_const.mul (hpow_cd (n + 1))) (ContDiffAt.sum hterm_cd),
          iteratedDeriv_finset_sum _ _ k 0 hterm_cd, iteratedDeriv_const_mul_field, mul_add, ← mul_assoc ((k.factorial : ℂ)⁻¹),
          mul_comm ((k.factorial : ℂ)⁻¹) ((n : ℂ)⁻¹), mul_assoc ((n : ℂ)⁻¹), hpow_eval (n + 1) k le_rfl, Finset.mul_sum,
          hsum_d]
        simp only [φ_p, φ_polySeq_succ, φ_step, eval_mul, eval_C, eval_add, eval_finsetSum]
  have hφ_deg_lead : ∀ k : ℕ, (φ_p k).natDegree ≤ n * k + 1 ∧
      (φ_p k).coeff (n * k + 1) = pochC (1 / (n : ℂ)) k / (k.factorial : ℂ) :=
    phi_polySeq_deg_lead (by omega : 2 ≤ n) c_q
  have hφ_cauchy : ∀ {R₁ : ℝ}, 0 < R₁ → R₁ < R₀ → ∀ z ∈ U_ext, ∀ k : ℕ, ‖(φ_p k).eval z‖ ≤ R_w / R₁ ^ k := fun {R₁} hR₁_pos hR₁_lt z hz k => by
    have hce := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ)) (f := fun β => Φ β z) k hR₁_pos
      ⟨(hPhi_beta_diff z hz).mono (ball_subset_ball hR₁_lt.le),
       (hPhi_beta_diff z hz).continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR₁_lt))⟩
      fun β hβ => hΦ_bd β (mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm] at hβ; linarith)) z hz.2
    have hid_eq : iteratedDeriv k (fun β => Φ β z) 0 = (k.factorial : ℂ) * (φ_p k).eval z := by
      rw [← hφ_eval_id z hz k, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
    rw [hid_eq, norm_mul, Complex.norm_natCast, mul_div_assoc] at hce
    exact le_of_mul_le_mul_left hce (by positivity : (0 : ℝ) < (k.factorial : ℝ))
  have hderiv_hasSum : ∀ β ∈ ball (0 : ℂ) R₀, ∀ z ∈ U_ext, HasSum (fun k : ℕ => (φ_p k).derivative.eval z * β ^ k) (deriv (Φ β) z) := by
    intro β hβ z hz; rw [mem_ball_zero_iff] at hβ
    let R₁ : ℝ := (‖β‖ + R₀) / 2; have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith [norm_nonneg β]
    let F_term : ℕ → ℂ → ℂ := fun k w => (φ_p k).eval w * β ^ k
    have hd_sum := Complex.hasSum_deriv_of_summable_norm (F := F_term)
      ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg β) hR₁_pos.le) ((div_lt_one hR₁_pos).mpr (by dsimp [R₁]; linarith))).mul_left R_w)
      (fun k w _ => (((φ_p k).hasDerivAt w).mul_const (β ^ k)).differentiableAt.differentiableWithinAt) hU_open
      (fun k w hw => by
        dsimp only [F_term]; rw [norm_mul, norm_pow, div_pow]
        exact (mul_le_mul_of_nonneg_right (hφ_cauchy hR₁_pos (by dsimp [R₁]; linarith) w hw k) (by positivity)).trans_eq (by ring)) hz
    have htsum_eq : deriv (fun w => ∑' k, F_term k w) z = deriv (Φ β) z := Filter.EventuallyEq.deriv_eq (by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact ((Complex.hasSum_taylorSeries_on_ball (hPhi_beta_diff w hw) (mem_ball_zero_iff.mpr hβ)).congr_fun
        fun k => by dsimp only [F_term]; rw [sub_zero, smul_eq_mul, smul_eq_mul, ← hφ_eval_id w hw k]; ring).tsum_eq)
    rw [htsum_eq] at hd_sum
    exact hd_sum.congr_fun fun k => (((φ_p k).hasDerivAt z).mul_const (β ^ k)).deriv.symm
  have hA0_eq1 : A_p 0 = 1 := A_polySeq_zero φ_p
  have hA1_eq : A_p 1 = C (1 / 2 : ℂ) *
      (C ((n : ℂ)⁻¹) * (Q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * Q.derivative))).derivative := by
    have hpow_zero : ∀ m : ℕ, powSumPoly m φ_p 0 = X ^ m := by
      intro m
      induction m with
      | zero => simp [powSumPoly]
      | succ m ih =>
        simp only [powSumPoly, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ih]
        rw [show φ_p 0 = X from φ_polySeq_zero n c_q, pow_succ']
    have hq_poly0 : polyOf (a 0) = Q := by rw [ha0]; exact polyOf_coeffsOf (by omega : 2 ≤ n) hQm hQd hQc
    have hcq0 : ∀ d : ℕ, c_q d 0 = (quotPoly n Q).coeff d := fun d => by
      simp [c_q, q_coeff, hq_poly0]
    have hqlc := quotPoly_leading_coeffs (by omega : 2 ≤ n) (a 0)
    rw [hq_poly0] at hqlc
    obtain ⟨hqlc1, hqlc2, hqlc3⟩ := hqlc
    have hφ1_eq : φ_p 1 = quotPoly n Q := by
      have hφ_step0 : φ_p 1 = C (n : ℂ)⁻¹ * X ^ (n + 1) +
          ∑ d ∈ Finset.range n, C ((quotPoly n Q).coeff d) * X ^ d := by
        rw [show φ_p 1 = φ_step n c_q φ_p 0 from φ_polySeq_succ n c_q 0]
        dsimp only [φ_step]
        simp only [zero_add, Nat.cast_one, inv_one, C_1, one_mul, Finset.range_one,
          Finset.sum_singleton, Nat.sub_zero, hpow_zero]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hcq0 d]
      rw [hφ_step0]
      apply Polynomial.ext
      intro k
      rw [coeff_add, coeff_C_mul_X_pow, finsetSum_coeff]
      simp_rw [coeff_C_mul_X_pow]
      by_cases hk_lt : k < n
      · rw [if_neg (by omega), zero_add, Finset.sum_eq_single k
          (fun d _ hd => if_neg hd.symm) (fun h => absurd (Finset.mem_range.mpr hk_lt) h), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun d hd => if_neg (fun heq : k = d => hk_lt (heq ▸ Finset.mem_range.mp hd))), add_zero]
        by_cases hkn : k = n
        · subst hkn; rw [if_neg (by omega), hqlc3]
        · by_cases hkn1 : k = n + 1
          · subst hkn1; rw [if_pos rfl, hqlc2]
          · rw [if_neg hkn1, coeff_eq_zero_of_natDegree_lt (by omega)]
    have hIoo_empty : Finset.Ioo 0 1 = ∅ := by ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]; omega
    have hA1_step : A_p 1 = C (1 / 2 : ℂ) * (φ_p 1).derivative := by
      rw [show A_p 1 = A_polySeq φ_p (0 + 1) from rfl, A_polySeq_succ, hIoo_empty, Finset.sum_empty, sub_zero]
    have hmd_eq : monicDeriv n Q = C ((n : ℂ)⁻¹) * Q.derivative := by
      rw [monicDeriv_eq_mul_inv_leadingCoeff (by omega) hQm hQd,
        leadingCoeff_derivative_of_monic (by omega) hQm hQd, mul_comm]
    rw [hA1_step, hφ1_eq, quotPoly, hmd_eq]
  exact ⟨A_p, hA0_eq1, hA1_eq, A_polySeq_deg_lead (by omega : 2 ≤ n) φ_p hφ_deg_lead, fun {r} hr0 hrR z hz1 hzs =>
    mobius_flow_parseval_on_disk hR₀_pos z (hderiv_Phi_beta_diff z ⟨hz1, hzs⟩) (hderiv_Phi_ne z ⟨hz1, hzs⟩)
      (hderiv_Phi_zero z ⟨hz1, hzs⟩) (A_polySeq_pow2_eq φ_p (φ_polySeq_zero n c_q)) (A_polySeq_zero φ_p)
      (fun β hβ => hderiv_hasSum β hβ z ⟨hz1, hzs⟩) hr0 hrR⟩

lemma mobius_source_flow_and_parseval {n : ℕ} (hn : 3 ≤ n) (Q : ℂ[X])
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0)
    (hQcv : ∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt1 : R₀ < 1) :
    let s : ℝ := (1 + R₀⁻¹) / 2
    ∃ (a : ℂ → Fin (n - 1) → ℂ) (Φ : ℂ → ℂ → ℂ) (A_poly : ℕ → ℂ[X]),
      a 0 = coeffsOf n Q ∧
      (∀ β ∈ closedBall (0 : ℂ) R₀, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun u : ℝ => a ((u : ℂ) * β)) (β • remCoeffs (a ((t : ℂ) * β))) (Icc 0 1) t) ∧
      DifferentiableOn ℂ a (ball 0 R₀) ∧ ContinuousOn a (closedBall 0 R₀) ∧
      (∀ β ∈ closedBall (0 : ℂ) R₀, ∀ y : ℂ, (polyOf (a β)).derivative.IsRoot y →
        ∃ z : ℂ, Q.derivative.IsRoot z ∧ (polyOf (a β)).eval y = Q.eval z / (1 - β * Q.eval z)) ∧
      (∀ β ∈ closedBall (0 : ℂ) R₀, InjOn (Φ β) {z : ℂ | ‖Q.eval z‖ < s}) ∧
      (∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z : ℂ, ‖Q.eval z‖ < s → (polyOf (a β)).eval (Φ β z) = Q.eval z / (1 - β * Q.eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) R₀, ∀ z : ℂ, 1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s → DifferentiableAt ℂ (Φ β) z) ∧
      ContinuousOn (fun p : ℂ × ℂ => deriv (Φ p.1) p.2) (ball (0 : ℂ) R₀ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}) ∧
      A_poly 0 = 1 ∧
      A_poly 1 = C (1 / 2 : ℂ) *
        (C ((n : ℂ)⁻¹) * (Q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * Q.derivative))).derivative ∧
      (∀ k : ℕ, (A_poly k).natDegree ≤ n * k ∧ (A_poly k).coeff (n * k) = pochC ((1 + 1 / (n : ℂ)) / 2) k / (k.factorial : ℂ)) ∧
      (∀ {r : ℝ}, 0 < r → r < R₀ → ∀ z : ℂ, 1 < ‖Q.eval z‖ → ‖Q.eval z‖ < s →
        HasSum (fun k : ℕ => ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k)
          ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (Φ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) z‖)) := by
  classical
  intro s
  let R₀_big : ℝ := (R₀ + 1) / 2
  obtain ⟨R_coeff, a, cF, v, _, hv_spec, ha0, ha_bd_big, hcp_beta_big, _, ha_diff_big, ha_ray_big, ha_deriv_big⟩ :=
    ode_complex_hasDerivAt_param_gen (by omega) Q hQm hQd hQc hQcv (hR₀_pos.trans (by change R₀ < (R₀ + 1) / 2; linarith)) (by change (R₀ + 1) / 2 < 1; linarith)
  have hcb_sub_ball : closedBall (0 : ℂ) R₀ ⊆ ball (0 : ℂ) R₀_big := closedBall_subset_ball (by change R₀ < (R₀ + 1) / 2; linarith)
  have hcb_sub_cb : closedBall (0 : ℂ) R₀ ⊆ closedBall (0 : ℂ) R₀_big := hcb_sub_ball.trans ball_subset_closedBall
  have ha_diff : DifferentiableOn ℂ a (ball 0 R₀) := ha_diff_big.mono (ball_subset_ball (by change R₀ ≤ (R₀ + 1) / 2; linarith))
  have ha_cont : ContinuousOn a (closedBall 0 R₀) := ha_diff_big.continuousOn.mono hcb_sub_ball
  have ha_bd : ∀ β ∈ closedBall (0 : ℂ) R₀, ‖a β‖ ≤ R_coeff := fun β hβ => ha_bd_big β (hcb_sub_cb hβ)
  have ha_deriv_cb : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ k : Fin (n - 1), HasDerivAt (fun w => a w k) (remCoeffs (a β) k) β :=
    fun β hβ => ha_deriv_big β (hcb_sub_ball hβ)
  have hs_gt1 : 1 < s := by
    have : 1 < R₀⁻¹ := by rw [← one_div]; exact (one_lt_div hR₀_pos).mpr hR₀_lt1
    dsimp [s]; linarith
  have hRs : R₀ * s < 1 := by
    have hmul : R₀ * s = (R₀ + 1) / 2 := by dsimp [s]; field_simp [hR₀_pos.ne']
    rw [hmul]; linarith
  let R_w : ℝ := max 2 (2 * ((n : ℝ) * R_coeff + s / (1 - R₀ * s) + 2))
  have hRw_pos : 0 ≤ R_w := le_trans (by norm_num) (le_max_left 2 _)
  have hsrc := src_ode_exists_global (by omega) R₀ R_coeff R_w hR₀_pos hRw_pos a ha_cont ha_bd
  let w_flow : ℂ → ℂ → ℝ → ℂ := fun β z => if h : β ∈ closedBall (0 : ℂ) R₀ then (hsrc β h z).choose else fun _ => z
  have hw_prop : ∀ {β : ℂ}, β ∈ closedBall (0 : ℂ) R₀ → ∀ z : ℂ, w_flow β z 0 = z ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (w_flow β z) (β * (quotPoly n (polyOf (a ((t : ℂ) * β)))).eval (clampC (R_w + 1) (w_flow β z t))) (Icc 0 1) t :=
    fun {β} hβ z => by
      have hw_eq : w_flow β z = (hsrc β hβ z).choose := dif_pos hβ
      rw [hw_eq]
      exact (hsrc β hβ z).choose_spec
  have hw_boot : ∀ {β : ℂ}, β ∈ closedBall (0 : ℂ) R₀ → ∀ {z : ℂ}, ‖Q.eval z‖ < s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w_flow β z t‖ ≤ R_w ∧ (polyOf (a ((t : ℂ) * β))).eval (w_flow β z t) = Q.eval z / (1 - (t : ℂ) * β * Q.eval z) :=
    fun {β} hβ {z} hz => src_ode_bootstrap (by omega) Q hQm hQd hQc R₀ R_coeff s hR₀_pos hR₀_lt1 hs_gt1 hRs
      a ha0 ha_bd (fun β hβ => ha_ray_big β (hcb_sub_cb hβ)) hβ hz (hw_prop hβ z).1 (hw_prop hβ z).2
  let Φ : ℂ → ℂ → ℂ := fun β z => w_flow β z 1
  have hΦ_eval : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ z : ℂ, ‖Q.eval z‖ < s → (polyOf (a β)).eval (Φ β z) = Q.eval z / (1 - β * Q.eval z) :=
    fun β hβ z hz => by simpa [Φ] using (hw_boot hβ hz 1 (right_mem_Icc.mpr zero_le_one)).2
  have hΦ_zero : ∀ z : ℂ, ‖Q.eval z‖ < s → Φ 0 z = z := fun z _ => by
    have h0 : (0 : ℂ) ∈ closedBall 0 R₀ := mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hR₀_pos.le)
    exact src_ode_unique_sub (by omega) R₀ R_coeff R_w hR₀_pos hRw_pos a ha_bd h0 zero_le_one le_rfl (hw_prop h0 z).1
      (hw_prop h0 z).2 (fun t _ => by simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) z) 1 (right_mem_Icc.mpr zero_le_one)
  have hcrit_witness : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ y : ℂ, (polyOf (a β)).derivative.IsRoot y →
      ∃ z : ℂ, Q.derivative.IsRoot z ∧ (polyOf (a β)).eval y = Q.eval z / (1 - β * Q.eval z) := fun β hβ y hy => by
    have hm := monic_polyOf (by omega : 2 ≤ n) (a β); have hd := natDegree_polyOf (by omega : 2 ≤ n) (a β)
    obtain ⟨cA, hcA⟩ := exists_roots_prod_of_monic (monic_monicDeriv (by omega : 2 ≤ n) hm hd) (natDegree_monicDeriv (by omega : 2 ≤ n) hm hd)
    have hmd_zero : (monicDeriv n (polyOf (a β))).eval y = 0 := by rw [monicDeriv, eval_mul, eval_C, hy, mul_zero]
    rw [hcA, eval_prod, Finset.prod_eq_zero_iff] at hmd_zero; obtain ⟨j₀, _, hj₀⟩ := hmd_zero
    have hcp_zero : (critPoly (a β)).eval ((polyOf (a β)).eval y) = 0 := by
      change (critPolyOfPoly n (polyOf (a β))).eval _ = 0
      rw [critPolyOfPoly_eq_prod (by omega : 2 ≤ n) hm hd hcA, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [sub_eq_zero.mp (by simpa using hj₀)])
    rw [hcp_beta_big β (hcb_sub_cb hβ), eval_prod, Finset.prod_eq_zero_iff] at hcp_zero; obtain ⟨k₀, _, hk₀⟩ := hcp_zero
    refine ⟨cF k₀, (hv_spec k₀).1, ?_⟩
    have hk₀' : (polyOf (a β)).eval y = mobiusValC β (v k₀) 1 := sub_eq_zero.mp (by simpa using hk₀)
    rw [hk₀']; dsimp only [mobiusValC]; rw [Complex.ofReal_one, one_mul, (hv_spec k₀).2.1]
  have hΦ_inj : ∀ β ∈ closedBall (0 : ℂ) R₀, InjOn (Φ β) {z : ℂ | ‖Q.eval z‖ < s} := fun β hβ z₁ _ z₂ _ heq => by
    have h1 := hw_prop hβ z₁; have h2 := hw_prop hβ z₂
    simpa [h1.1, h2.1] using injOn_src_flow (by omega) R₀ R_coeff R_w hR₀_pos hRw_pos a ha_bd hβ h1.2 h2.2 heq
  obtain ⟨C_z, C_β, hCz_nn, hCβ_nn, hPhi_lip_z, hPhi_lip_beta⟩ := mobius_Phi_lip hn hR₀_pos hRw_pos a ha_bd ha_deriv_cb w_flow hw_prop
  obtain ⟨hPhi_z_diff, hderiv_Phi_joint_cont, hPhi_beta_deriv, hPhi_beta_diff, hderiv_Phi_beta_diff, hderiv_Phi_ne, hderiv_Phi_zero⟩ :=
    mobius_Phi_derivs hn Q hQcv hR₀_pos hs_gt1 hRs hCz_nn hCβ_nn a ha_diff ha_cont ha_deriv_cb hcrit_witness Φ hΦ_eval hΦ_zero hPhi_lip_z hPhi_lip_beta
  obtain ⟨A_p, hA0_eq1, hA1_eq, hA_deg_lead, hparseval_z⟩ := mobius_taylor_coeffs hn Q hQm hQd hQc hR₀_pos a ha0 ha_diff Φ
    (fun β hβ z hz => (hw_boot hβ hz 1 (right_mem_Icc.mpr zero_le_one)).1)
    hΦ_zero hPhi_beta_deriv hPhi_beta_diff hderiv_Phi_beta_diff hderiv_Phi_ne hderiv_Phi_zero
  exact ⟨a, Φ, A_p, ha0, (fun β hβ => ha_ray_big β (hcb_sub_cb hβ)), ha_diff, ha_cont, hcrit_witness,
    hΦ_inj, hΦ_eval, fun β hβ z hz1 hzs => hPhi_z_diff β hβ z ⟨hz1, hzs⟩,
    hderiv_Phi_joint_cont, hA0_eq1, hA1_eq, hA_deg_lead, hparseval_z⟩

end TaylorAndParsevalSection

end QuotFlowAndTaylor

lemma coeff_comp_C_mul_X (p : ℂ[X]) (σ : ℂ) (m : ℕ) :
    (p.comp (C σ * X)).coeff m = p.coeff m * σ ^ m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq, add_mul]
  | monomial d a =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    simp only [coeff_C_mul_X_pow]
    by_cases h : m = d <;> simp [h]

private lemma mobius_P_props {n : ℕ} (hn : 3 ≤ n) (Q : ℂ[X])
    (hQcv : ∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1)
    {r R₀ ρ_r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hρr_pos : 0 < ρ_r) (hρr_pow : ρ_r ^ n = 1 - r ^ 2)
    {a_r : ℂ → Fin (n - 1) → ℂ} (ha_cont : ContinuousOn a_r (closedBall 0 R₀))
    (hβ_mem_cb : ∀ t : ℝ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) R₀)
    (hcrit_w : ∀ β ∈ closedBall (0 : ℂ) R₀, ∀ y : ℂ, (polyOf (a_r β)).derivative.IsRoot y →
      ∃ z : ℂ, Q.derivative.IsRoot z ∧ (polyOf (a_r β)).eval y = Q.eval z / (1 - β * Q.eval z))
    (P : ℝ → ℂ[X])
    (hP_eq : ∀ t : ℝ, P t = C ((1 - r ^ 2 : ℝ) : ℂ) *
      (polyOf (a_r ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))).comp (C ((ρ_r : ℝ)⁻¹ : ℂ) * X) -
      C (starRingEnd ℂ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))) :
    (∀ t : ℝ, (P t).Monic ∧ (P t).natDegree = n ∧
      (∀ y : ℂ, (P t).derivative.IsRoot y → ‖(P t).eval y‖ ≤ 1) ∧
      (∀ y : ℂ, (P t).derivative.IsRoot y → ∃ z : ℂ, Q.derivative.IsRoot z ∧
        (P t).eval y = (Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) /
          (1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Q.eval z))) ∧
    (∀ m : ℕ, Continuous (fun t : ℝ => (P t).coeff m)) := by
  have hn0 : 0 < n := by omega
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hσ_ne : ((ρ_r : ℝ)⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hρr_pos.ne')
  have hlam_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1r2_pos.ne'
  have hlam_sig : ((1 - r ^ 2 : ℝ) : ℂ) * ((ρ_r : ℝ)⁻¹ : ℂ) ^ n = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, hρr_pow, mul_inv_cancel₀ h1r2_pos.ne', Complex.ofReal_one]
  refine ⟨fun t => ?_, fun m => ?_⟩
  · let β_t : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I); let F_t : ℂ[X] := polyOf (a_r β_t)
    have hFm := monic_polyOf (by omega : 2 ≤ n) (a_r β_t); have hFd := natDegree_polyOf (by omega : 2 ≤ n) (a_r β_t)
    have hF_split : F_t = X ^ n + ∑ m ∈ Finset.range n, C (F_t.coeff m) * X ^ m := by
      apply Polynomial.ext; intro k; rw [coeff_add, coeff_X_pow, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
      by_cases hk : k < n
      · rw [if_neg hk.ne, zero_add, Finset.sum_eq_single k (fun j _ hj => if_neg hj.symm) (fun h => absurd (Finset.mem_range.mpr hk) h), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)), add_zero]
        by_cases hkn : k = n
        · subst hkn; rw [if_pos rfl]; simpa [Polynomial.leadingCoeff, hFd] using hFm.leadingCoeff
        · rw [if_neg hkn]; exact coeff_eq_zero_of_natDegree_lt (by rw [hFd]; omega)
    have hP_split : P t = X ^ n + (C ((1 - r ^ 2 : ℝ) : ℂ) * (∑ m ∈ Finset.range n, C (F_t.coeff m * ((ρ_r : ℝ)⁻¹ : ℂ) ^ m) * X ^ m) - C (starRingEnd ℂ β_t)) := by
      rw [hP_eq t]
      have hcomp_eq : F_t.comp (C ((ρ_r : ℝ)⁻¹ : ℂ) * X) = C (((ρ_r : ℝ)⁻¹ : ℂ) ^ n) * X ^ n + ∑ m ∈ Finset.range n, C (F_t.coeff m * ((ρ_r : ℝ)⁻¹ : ℂ) ^ m) * X ^ m := by
        conv_lhs => rw [hF_split]
        simp only [add_comp, pow_comp, X_comp, mul_pow, ← C_pow, sum_comp, mul_comp, C_comp, ← mul_assoc, ← C_mul]
      rw [hcomp_eq, mul_add, ← mul_assoc, ← C_mul, hlam_sig, C_1, one_mul]; ring
    have htail_deg : (C ((1 - r ^ 2 : ℝ) : ℂ) * (∑ m ∈ Finset.range n, C (F_t.coeff m * ((ρ_r : ℝ)⁻¹ : ℂ) ^ m) * X ^ m) - C (starRingEnd ℂ β_t)).natDegree < n :=
      (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt ((natDegree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff hn0).mpr fun m hm => (natDegree_C_mul_X_pow_le _ _).trans_lt (Finset.mem_range.mp hm)))) (by rw [natDegree_C]; omega))
    have htail_deg' : (C ((1 - r ^ 2 : ℝ) : ℂ) * (∑ m ∈ Finset.range n, C (F_t.coeff m * ((ρ_r : ℝ)⁻¹ : ℂ) ^ m) * X ^ m) - C (starRingEnd ℂ β_t)).degree < (X ^ n : ℂ[X]).degree := by
      rw [degree_X_pow]
      by_cases h0 : C ((1 - r ^ 2 : ℝ) : ℂ) * (∑ m ∈ Finset.range n, C (F_t.coeff m * ((ρ_r : ℝ)⁻¹ : ℂ) ^ m) * X ^ m) - C (starRingEnd ℂ β_t) = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
      · rw [degree_eq_natDegree h0]; exact Nat.cast_lt.mpr htail_deg
    have hconj_β : starRingEnd ℂ β_t = (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by
      dsimp [β_t]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; congr 1; ring
    have hβn : ‖β_t‖ = r := by simp [β_t, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I]
    have hcrit_P : ∀ y : ℂ, (P t).derivative.IsRoot y → ∃ z : ℂ, Q.derivative.IsRoot z ∧
        (P t).eval y = (Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) / (1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Q.eval z) := fun y hy => by
      have hderiv_P : (P t).derivative = C (((1 - r ^ 2 : ℝ) : ℂ) * ((ρ_r : ℝ)⁻¹ : ℂ)) * F_t.derivative.comp (C ((ρ_r : ℝ)⁻¹ : ℂ) * X) := by
        rw [hP_eq t, derivative_sub, derivative_C, sub_zero, derivative_C_mul, derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one, ← mul_assoc, ← C_mul]
      rw [IsRoot, hderiv_P, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X] at hy
      obtain ⟨z, hz_root, hz_eq⟩ := hcrit_w β_t (hβ_mem_cb t) (((ρ_r : ℝ)⁻¹ : ℂ) * y) ((mul_eq_zero.mp hy).resolve_left (mul_ne_zero hlam_ne hσ_ne))
      refine ⟨z, hz_root, ?_⟩
      have hev_P : (P t).eval y = ((1 - r ^ 2 : ℝ) : ℂ) * F_t.eval (((ρ_r : ℝ)⁻¹ : ℂ) * y) - starRingEnd ℂ β_t := by
        rw [hP_eq t, eval_sub, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, eval_C]
      have hden_ne : 1 - β_t * Q.eval z ≠ 0 := fun h0 => by
        have hn1 : ‖(1 : ℂ)‖ < 1 := by rw [sub_eq_zero.mp h0, norm_mul, hβn]; exact (mul_le_mul_of_nonneg_left (hQcv z hz_root) hr.1.le).trans_lt (by linarith [hr.2])
        simp at hn1
      have hprod_β : β_t * ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) = ((r ^ 2 : ℝ) : ℂ) := by
        calc β_t * ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I))
            = ((r : ℂ) ^ 2) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I)) := by dsimp [β_t]; ring
          _ = ((r ^ 2 : ℝ) : ℂ) := by rw [← Complex.exp_add, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]; push_cast; ring
      have hden_rhs : 1 - Q.eval z * (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := by
        convert hden_ne using 2; dsimp [β_t]; ring
      rw [hev_P, hz_eq, hconj_β]; dsimp [β_t] at hden_ne hprod_β ⊢
      rw [show (1 : ℂ) - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Q.eval z =
        1 - Q.eval z * (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) by ring]
      field_simp [hden_rhs]
      have hnum : ((1 - r ^ 2 : ℝ) : ℂ) * Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) * (1 - Q.eval z * (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by
        calc ((1 - r ^ 2 : ℝ) : ℂ) * Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) * (1 - Q.eval z * (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            = (1 - ((r ^ 2 : ℝ) : ℂ)) * Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) + (β_t * ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I))) * Q.eval z := by dsimp [β_t]; push_cast; ring
          _ = Q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by rw [hprod_β]; ring
      simp only [neg_mul] at hnum ⊢
      linear_combination hnum
    refine ⟨by rw [hP_split]; exact (monic_X_pow n).add_of_left htail_deg',
      by rw [hP_split, natDegree_add_eq_left_of_degree_lt htail_deg', natDegree_X_pow],
      fun y hy => ?_, hcrit_P⟩
    obtain ⟨z, hz_root, hy_eq⟩ := hcrit_P y hy; rw [hy_eq, ← hconj_β]
    exact (norm_mobius_disk_le_one (by rw [hβn]; exact hr.2) (hQcv z hz_root)).2
  · rw [show (fun t : ℝ => (P t).coeff m) = fun t : ℝ => ((1 - r ^ 2 : ℝ) : ℂ) * ((polyOf (a_r ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))).coeff m * ((ρ_r : ℝ)⁻¹ : ℂ) ^ m) -
      (if m = 0 then starRingEnd ℂ ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) else 0) from by ext t; rw [hP_eq t, coeff_sub, coeff_C_mul, coeff_comp_C_mul_X, coeff_C]]
    have hβ_cont : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    refine (continuous_const.mul (((contDiff_polyOf_coeff (by omega : 2 ≤ n) m).continuous.comp (ha_cont.comp_continuous hβ_cont hβ_mem_cb)).mul continuous_const)).sub ?_
    split_ifs <;> [exact Complex.continuous_conj.comp hβ_cont; exact continuous_const]

section BoundaryMobiusH1

open Matrix

lemma hasDerivAt_mobiusValC_of_denom_ne {β v : ℂ} {s : ℝ}
    (hden : 1 - (s : ℂ) * β * v ≠ 0) :
    HasDerivAt (fun t : ℝ => mobiusValC β v t) (β * (mobiusValC β v s) ^ 2) s := by
  have hlin : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * β * v) (-β * v) s := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    exact (((ht.mul_const β).mul_const v).const_sub (1 : ℂ)).congr_deriv (by ring)
  have hdiv := (hasDerivAt_const s v).div hlin hden
  exact hdiv.congr_deriv (by dsimp only [mobiusValC]; field_simp [hden]; ring)

lemma critPoly_eq_mobius_of_complex_ode_unit {n : ℕ} (hn : 2 ≤ n)
    {β : ℂ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {α : ℝ → Fin (n - 1) → ℂ}
    (hα_cont : ContinuousOn α (Icc 0 b))
    (hα_ode : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt α (β • remCoeffs (α s)) (Icc 0 b) s)
    {v : Fin (n - 1) → ℂ}
    (hden : ∀ j : Fin (n - 1), ∀ s ∈ Icc (0 : ℝ) 1, 1 - (s : ℂ) * β * v j ≠ 0)
    (hinit : critPoly (α 0) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) 0))) :
    ∀ s ∈ Icc (0 : ℝ) b, critPoly (α s) = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) s)) := by
  let Mpoly : ℝ → ℂ[X] := fun s => ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) s))
  let cvec : ℝ → Fin (n - 1) → ℂ := fun s k => (critPoly (α s)).coeff k
  let mvec : ℝ → Fin (n - 1) → ℂ := fun s k => (Mpoly s).coeff k
  have hc_mon : ∀ s, (critPoly (α s)).Monic := fun s => Matrix.charpoly_monic _
  have hc_deg : ∀ s, (critPoly (α s)).natDegree = n - 1 := fun s => by
    rw [critPoly, critPolyOfPoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hm_mon : ∀ s, (Mpoly s).Monic := fun s =>
    monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hm_deg : ∀ s, (Mpoly s).natDegree = n - 1 := fun s => by
    dsimp only [Mpoly]
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp [natDegree_X_sub_C]
  have hc_deriv_icc : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt cvec (critVFC (n - 1) β (cvec s)) (Icc 0 b) s := by
    intro s hs
    rw [hasDerivWithinAt_pi]
    intro k
    have hk := hasDerivWithinAt_critPoly_of_complex_ode hn β (hα_ode s hs) k
    have hcp : monicPoly (n - 1) (cvec s) = critPoly (α s) :=
      monicPoly_of_monic (hc_mon s) (hc_deg s)
    refine hk.congr_deriv ?_
    simp only [critVFC, hcp]
    try rfl
  have hm_deriv : ∀ s ∈ Icc (0 : ℝ) b,
      HasDerivWithinAt mvec (critVFC (n - 1) β (mvec s)) (Icc 0 b) s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hb1⟩
    rw [hasDerivWithinAt_pi]
    intro k
    have h1 := hasDerivAt_prod_X_sub_C_of_sq Finset.univ (w := fun j => mobiusValC β (v j))
      (c := β) (s := s) (fun j _ => hasDerivAt_mobiusValC_of_denom_ne (hden j s hs01)) k
    have hmp : monicPoly (n - 1) (mvec s) = Mpoly s :=
      monicPoly_of_monic (hm_mon s) (hm_deg s)
    have hcm1 : (Mpoly s).coeff (n - 1 - 1) = -∑ j : Fin (n - 1), mobiusValC β (v j) s := by
      have := prod_X_sub_C_coeff_sub_one Finset.univ (fun j : Fin (n - 1) => mobiusValC β (v j) s)
        (by simp; omega)
      simpa [Mpoly] using this
    refine (h1.hasDerivWithinAt (s := Icc 0 b)).congr_deriv ?_
    simp only [critVFC, hmp, critRHS, Finset.card_univ, Fintype.card_fin, hcm1, map_neg,
      sub_neg_eq_add]
    try rfl
  have hc_cont : ContinuousOn cvec (Icc 0 b) :=
    fun s hs => (hc_deriv_icc s hs).continuousWithinAt
  have hm_cont : ContinuousOn mvec (Icc 0 b) :=
    fun s hs => (hm_deriv s hs).continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  let B : ℝ := max (max B₁ B₂) 1
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff_critVFC (n - 1) β) (0 : Fin (n - 1) → ℂ) B
  have hc_mem : ∀ t ∈ Ico (0 : ℝ) b, cvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₁ t (Ico_subset_Icc_self ht)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_mem : ∀ t ∈ Ico (0 : ℝ) b, mvec t ∈ closedBall (0 : Fin (n - 1) → ℂ) B := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact le_trans (hB₂ t (Ico_subset_Icc_self ht)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc_deriv : ∀ t ∈ Ico (0 : ℝ) b,
      HasDerivWithinAt cvec (critVFC (n - 1) β (cvec t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t) := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (hc_deriv_icc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hm_deriv_w : ∀ t ∈ Ico (0 : ℝ) b,
      HasDerivWithinAt mvec (critVFC (n - 1) β (mvec t)) (Ici t) t := by
    intro t ht
    have hnhds : Icc (0 : ℝ) b ∈ nhdsWithin t (Ici t) := by
      refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
      rintro u ⟨hu1, hu2⟩; exact ⟨le_trans ht.1 hu2, le_of_lt hu1⟩
    exact (hm_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
  have hinit_d : dist (cvec 0) (mvec 0) ≤ 0 := by
    have h0 : cvec 0 = mvec 0 := by ext k; simp only [cvec, mvec, Mpoly, hinit]
    rw [h0, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => critVFC (n - 1) β y)
    (s := fun _ => closedBall 0 B)
    (fun _ _ => hK) hc_cont hc_deriv hc_mem hm_cont hm_deriv_w hm_mem hinit_d
  intro s hs
  have heq_vec : cvec s = mvec s := dist_le_zero.mp (by simpa only [zero_mul] using hdist s hs)
  change critPoly (α s) = Mpoly s
  rw [← monicPoly_of_monic (hc_mon s) (hc_deg s), ← monicPoly_of_monic (hm_mon s) (hm_deg s)]
  exact congr_arg (monicPoly (n - 1)) heq_vec

lemma critVals_bound_of_critPoly_eq_mobius_unit {n : ℕ} (hn : 2 ≤ n)
    {β : ℂ} {a : Fin (n - 1) → ℂ} {v : Fin (n - 1) → ℂ} {s : ℝ} {M_bd : ℝ}
    (hm_bd : ∀ j : Fin (n - 1), ‖mobiusValC β (v j) s‖ ≤ M_bd)
    (hcp : critPoly a = ∏ j : Fin (n - 1), (X - C (mobiusValC β (v j) s))) :
    ∀ x : ℂ, (polyOf a).derivative.IsRoot x → ‖(polyOf a).eval x‖ ≤ M_bd := by
  intro x hx
  have hm := monic_polyOf hn a
  have hd := natDegree_polyOf hn a
  have hc := coeff_sub_one_polyOf hn a
  obtain ⟨cA, hcA⟩ := exists_roots_prod_of_monic
    (monic_monicDeriv hn hm hd) (natDegree_monicDeriv hn hm hd)
  have hprod := critPolyOfPoly_eq_prod hn hm hd hcA
  have hmonDeriv_zero : (monicDeriv n (polyOf a)).eval x = 0 := by
    rw [monicDeriv, eval_mul, eval_C, hx, mul_zero]
  rw [hcA, eval_prod, Finset.prod_eq_zero_iff] at hmonDeriv_zero
  obtain ⟨j₀, _, hj₀⟩ := hmonDeriv_zero
  have hx_eq : x = cA j₀ := sub_eq_zero.mp (by simpa using hj₀)
  have hcrit_eval : (critPoly a).eval ((polyOf a).eval x) = 0 := by
    change (critPolyOfPoly n (polyOf a)).eval _ = 0
    rw [hprod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hx_eq])
  rw [hcp, eval_prod, Finset.prod_eq_zero_iff] at hcrit_eval
  obtain ⟨k₀, _, hk₀⟩ := hcrit_eval
  have hev : (polyOf a).eval x = mobiusValC β (v k₀) s := sub_eq_zero.mp (by simpa using hk₀)
  rw [hev]
  exact hm_bd k₀

lemma exists_global_ode_unit_ray {n : ℕ} (hn : 3 ≤ n) (Q : ℂ[X])
    (hQm : Q.Monic) (hQd : Q.natDegree = n) (hQc : Q.coeff (n - 1) = 0)
    (hQcv : ∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1)
    {β₀ : ℂ} (hβ₀ : ‖β₀‖ = 1)
    (hreg : ∀ z : ℂ, Q.derivative.IsRoot z → β₀ * Q.eval z ≠ 1) :
    ∃ (R_coeff M_t : ℝ) (cF v : Fin (n - 1) → ℂ) (y : ℝ → Fin (n - 1) → ℂ),
      0 < R_coeff ∧ 0 < M_t ∧
      (∀ j : Fin (n - 1), Q.derivative.IsRoot (cF j) ∧ v j = Q.eval (cF j) ∧ ‖v j‖ ≤ 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n - 1),
        1 - (s : ℂ) * ((r : ℂ) * β₀) * v j ≠ 0 ∧
        ‖mobiusValC ((r : ℂ) * β₀) (v j) s‖ ≤ M_t) ∧
      (∀ a : Fin (n - 1) → ℂ, (∀ x : ℂ, (polyOf a).derivative.IsRoot x → ‖(polyOf a).eval x‖ ≤ M_t) →
        ‖a‖ ≤ R_coeff) ∧
      y 0 = coeffsOf n Q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ‖y s‖ ≤ R_coeff) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (β₀ • remCoeffs (y s)) (Icc 0 1) s) ∧
      critPoly (coeffsOf n Q) = ∏ j : Fin (n - 1), (X - C (mobiusValC β₀ (v j) 0)) ∧
      critPoly (y 1) = ∏ j : Fin (n - 1), (X - C (mobiusValC β₀ (v j) 1)) := by
  obtain ⟨cF, v, hv_spec, hQ_cp⟩ := F_critPoly_eq_mobius_roots (by omega) Q hQm hQd hQc hQcv
  have hn1_pos : 0 < n - 1 := by omega
  have hden_pos : ∀ j : Fin (n - 1), ∀ u ∈ Icc (0 : ℝ) 1, 0 < ‖1 - (u : ℂ) * β₀ * v j‖ := by
    intro j u hu
    rw [norm_pos_iff]
    rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · simp only [Complex.ofReal_one, one_mul]
      exact sub_ne_zero.mpr (fun h => hreg (cF j) (hv_spec j).1 (by rw [← (hv_spec j).2.1]; exact h.symm))
    · intro h0
      have h1 : (1 : ℂ) = (u : ℂ) * β₀ * v j := sub_eq_zero.mp h0
      have hprod : ‖(u : ℂ) * β₀ * v j‖ ≤ u := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1, hβ₀, mul_one]
        exact mul_le_of_le_one_right hu.1 (hv_spec j).2.2
      rw [← h1, norm_one] at hprod
      linarith
  have hmin_j : ∀ j : Fin (n - 1), ∃ d_j > 0, ∀ u ∈ Icc (0 : ℝ) 1, d_j ≤ ‖1 - (u : ℂ) * β₀ * v j‖ := by
    intro j
    have hcont : ContinuousOn (fun u : ℝ => ‖1 - (u : ℂ) * β₀ * v j‖) (Icc 0 1) := by
      have hc : Continuous (fun u : ℝ => ‖1 - (u : ℂ) * β₀ * v j‖) := by fun_prop
      exact hc.continuousOn
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩ hcont
    exact ⟨‖1 - (u₀ : ℂ) * β₀ * v j‖, hden_pos j u₀ hu₀_mem, fun u hu => hu₀_min hu⟩
  choose d_j hd_pos hd_le using hmin_j
  let δ_t : ℝ := (Finset.univ : Finset (Fin (n - 1))).inf' ⟨⟨0, hn1_pos⟩, Finset.mem_univ _⟩ d_j
  have hδ_pos : 0 < δ_t := (Finset.lt_inf'_iff _).mpr fun j _ => hd_pos j
  let M_t : ℝ := δ_t⁻¹
  have hM_pos : 0 < M_t := inv_pos.mpr hδ_pos
  have hmob_bd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n - 1),
      1 - (s : ℂ) * ((r : ℂ) * β₀) * v j ≠ 0 ∧
      ‖mobiusValC ((r : ℂ) * β₀) (v j) s‖ ≤ M_t := by
    intro r hr s hs j
    have hsr_mem : s * r ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hr.1, mul_le_one₀ hs.2 hr.1 hr.2⟩
    have hden_eq : (1 : ℂ) - (s : ℂ) * ((r : ℂ) * β₀) * v j = 1 - ((s * r : ℝ) : ℂ) * β₀ * v j := by
      push_cast; ring
    have hlow : δ_t ≤ ‖1 - (s : ℂ) * ((r : ℂ) * β₀) * v j‖ := by
      rw [hden_eq]
      exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (hd_le j (s * r) hsr_mem)
    have hne : 1 - (s : ℂ) * ((r : ℂ) * β₀) * v j ≠ 0 :=
      norm_pos_iff.mp (hδ_pos.trans_le hlow)
    refine ⟨hne, ?_⟩
    dsimp only [mobiusValC]
    rw [norm_div]
    calc ‖v j‖ / ‖1 - (s : ℂ) * ((r : ℂ) * β₀) * v j‖
        ≤ 1 / δ_t := div_le_div₀ zero_le_one (hv_spec j).2.2 hδ_pos hlow
      _ = M_t := one_div _
  obtain ⟨R_coeff, hR_pos, hR_bd⟩ := exists_coeff_bound_of_critVal_bound (by omega : 2 ≤ n) (M := M_t) hM_pos.le
  have h0_mem : ‖coeffsOf n Q‖ ≤ R_coeff := by
    apply hR_bd
    have hcp0 := hQ_cp β₀
    have hmb0 : ∀ j : Fin (n - 1), ‖mobiusValC β₀ (v j) 0‖ ≤ M_t := fun j => by
      simpa using (hmob_bd 1 (right_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one) j).2
    exact critVals_bound_of_critPoly_eq_mobius_unit (by omega) hmb0 hcp0
  let R_box : ℝ := R_coeff + 1
  have hrem_cont : Continuous (remCoeffs (n := n)) := (differentiable_remCoeffs (by omega)).continuous
  obtain ⟨L_raw, hL_raw⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_box).exists_bound_of_continuousOn
    hrem_cont.continuousOn
  obtain ⟨K_vf, hK_vf⟩ := lipschitzOnWith_closedBall_of_contDiff
    (contDiff1_remCoeffs (by omega)) (0 : Fin (n - 1) → ℂ) R_box
  let L_vf : ℝ≥0 := ⟨max L_raw 1, by positivity⟩
  let N : ℕ := Nat.ceil (L_vf : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN_ge : (L_vf : ℝ) ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  have hden_β₀ : ∀ j : Fin (n - 1), ∀ s ∈ Icc (0 : ℝ) 1, 1 - (s : ℂ) * β₀ * v j ≠ 0 := fun j s hs => by
    simpa using (hmob_bd 1 (right_mem_Icc.mpr zero_le_one) s hs j).1
  have hmb_β₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n - 1), ‖mobiusValC β₀ (v j) s‖ ≤ M_t := fun s hs j => by
    simpa using (hmob_bd 1 (right_mem_Icc.mpr zero_le_one) s hs j).2
  have hstep_claim : ∀ k : ℕ, k ≤ N →
      ∃ y : ℝ → Fin (n - 1) → ℂ,
        y 0 = coeffsOf n Q ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)), ‖y s‖ ≤ R_coeff) ∧
        (∀ s ∈ Icc (0 : ℝ) ((k : ℝ) / (N : ℝ)),
          HasDerivWithinAt y (β₀ • remCoeffs (y s)) (Icc 0 ((k : ℝ) / (N : ℝ))) s) := by
    intro k hkN
    induction k with
    | zero =>
      refine ⟨fun _ => coeffsOf n Q, rfl, fun _ _ => h0_mem, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_div] at hs ⊢
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      exact hasDerivWithinAt_singleton_any _ _ 0
    | succ k ih =>
      obtain ⟨y_prev, hy0, hy_bd, hy_ode⟩ := ih (Nat.le_of_succ_le hkN)
      let tmin : ℝ := (k : ℝ) / (N : ℝ)
      let tmax : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht_le : tmin ≤ tmax := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have ht0_mem : (0 : ℝ) ≤ tmin := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have htmax_le1 : tmax ≤ 1 := by
        dsimp only [tmax]; rw [div_le_one (by positivity)]; exact_mod_cast hkN
      let t₀ : Icc tmin tmax := ⟨tmin, left_mem_Icc.mpr ht_le⟩
      let x₀ : Fin (n - 1) → ℂ := y_prev tmin
      have hx₀_bd : ‖x₀‖ ≤ R_coeff := hy_bd tmin ⟨ht0_mem, le_rfl⟩
      have hball_sub : closedBall x₀ ((1 : ℝ≥0) : ℝ) ⊆ closedBall (0 : Fin (n - 1) → ℂ) R_box := by
        intro z hz
        rw [mem_closedBall_iff_norm] at hz
        rw [mem_closedBall_zero_iff]
        calc ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
          _ ≤ 1 + R_coeff := add_le_add hz hx₀_bd
          _ = R_box := by dsimp [R_box]; ring
      let vf : ℝ → (Fin (n - 1) → ℂ) → (Fin (n - 1) → ℂ) := fun _ x => β₀ • remCoeffs x
      have hPL : IsPicardLindelof vf t₀ x₀ 1 0 L_vf K_vf := {
        lipschitzOnWith := fun _ _ => by
          refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
          rw [dist_eq_norm, dist_eq_norm]; dsimp only [vf]; rw [← smul_sub, norm_smul, hβ₀, one_mul]
          have hl := hK_vf.dist_le_mul x (hball_sub hx) y (hball_sub hy)
          rwa [dist_eq_norm, dist_eq_norm] at hl
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x hx => by
          dsimp only [vf]; rw [norm_smul, hβ₀, one_mul]
          exact (hL_raw x (hball_sub hx)).trans (le_max_left _ _)
        mul_max_le := by
          have hsub : max (tmax - t₀) (t₀ - tmin) = 1 / (N : ℝ) := by
            dsimp only [t₀, tmin, tmax]
            have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
            rw [h1, sub_self, max_eq_left (by positivity)]
          rw [hsub]
          have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
          calc (L_vf : ℝ) * (1 / (N : ℝ)) = (L_vf : ℝ) / (N : ℝ) := by ring
            _ ≤ 1 := (div_le_one hN0).mpr hN_ge
            _ = ((1 : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) := by norm_num
      }
      obtain ⟨α, hα0, hα_ode⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let y_new : ℝ → Fin (n - 1) → ℂ := fun s => if s ≤ tmin then y_prev s else α s
      have hy_patch := hasDerivWithinAt_patch ht0_mem ht_le (hα0.symm) hy_ode hα_ode
      have hy_cont : ContinuousOn y_new (Icc 0 tmax) := fun s hs => (hy_patch s hs).continuousWithinAt
      have hy_new0 : y_new 0 = coeffsOf n Q := by dsimp only [y_new]; rw [if_pos ht0_mem, hy0]
      have hcp_init : critPoly (y_new 0) = ∏ j : Fin (n - 1), (X - C (mobiusValC β₀ (v j) 0)) := by
        rw [hy_new0]; exact hQ_cp β₀
      have hcp_all := critPoly_eq_mobius_of_complex_ode_unit (by omega) (le_trans ht0_mem ht_le) htmax_le1
        hy_cont hy_patch hden_β₀ hcp_init
      have hy_bd_new : ∀ s ∈ Icc (0 : ℝ) tmax, ‖y_new s‖ ≤ R_coeff := fun s hs =>
        hR_bd _ (critVals_bound_of_critPoly_eq_mobius_unit (by omega)
          (hmb_β₀ s ⟨hs.1, hs.2.trans htmax_le1⟩) (hcp_all s hs))
      exact ⟨y_new, hy_new0, hy_bd_new, hy_patch⟩
  obtain ⟨y, hy0, hy_bd, hy_ode⟩ := hstep_claim N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN_pos.ne')
  rw [hNN] at hy_bd hy_ode
  have hcp_1 := critPoly_eq_mobius_of_complex_ode_unit (by omega) zero_le_one le_rfl
    (fun s hs => (hy_ode s hs).continuousWithinAt) hy_ode hden_β₀ (hy0 ▸ hQ_cp β₀)
    1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨R_coeff, M_t, cF, v, y, hR_pos, hM_pos, hv_spec, hmob_bd, hR_bd, hy0, hy_bd, hy_ode, hQ_cp β₀, hcp_1⟩

end BoundaryMobiusH1

lemma h1_main :
    ∀ n : ℕ, 3 ≤ n → let x : ℝ := 1 / n;
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
      (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
      ∃ (F : ℝ → ℂ[X]) (P : ℝ → ℝ → ℂ[X]),
        (∀ t : ℝ, (∀ z, q.derivative.IsRoot z → Complex.exp ((t : ℂ) * Complex.I) * q.eval z ≠ 1) →
          (F t).Monic ∧ (F t).natDegree = n ∧
          (∀ z, q.derivative.IsRoot z → ∃ y, (F t).derivative.IsRoot y ∧
            (F t).eval y = q.eval z / (1 - Complex.exp ((t : ℂ) * Complex.I) * q.eval z)) ∧
          ∀ k, Tendsto (fun r : ℝ => (C ((1 - r ^ 2 : ℂ)⁻¹) *
            ((P r t).comp (C (((1 - r ^ 2) ^ x : ℝ) : ℂ) * X) +
              C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)))).coeff k)
            (nhdsWithin 1 (Iio 1)) (nhds ((F t).coeff k))) ∧
        (∀ r ∈ Ioo (0 : ℝ) 1,
          (∀ t : ℝ, (P r t).Monic ∧ (P r t).natDegree = n ∧
            ∀ y, (P r t).derivative.IsRoot y → ∃ z, q.derivative.IsRoot z ∧
              (P r t).eval y = (q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) /
                (1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * q.eval z)) ∧
          (∀ m : Fin n, Continuous (fun t : ℝ => (P r t).coeff m)) ∧
          ∃ (s : ℝ) (Φ : ℝ → ℂ → ℂ) (A_poly : ℕ → ℂ[X]),
            1 < s ∧ r * s < 1 ∧
            (∀ t : ℝ, InjOn (Φ t) {z : ℂ | ‖q.eval z‖ < s}) ∧
            (∀ t : ℝ, ∀ z : ℂ, ‖q.eval z‖ < s →
              (P r t).eval ((((1 - r ^ 2) ^ x : ℝ) : ℂ) * Φ t z) =
                (q.eval z - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) /
                  (1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * q.eval z)) ∧
            (∀ t : ℝ, ∀ z : ℂ, 1 < ‖q.eval z‖ → ‖q.eval z‖ < s → DifferentiableAt ℂ (Φ t) z) ∧
            ContinuousOn (fun p : ℝ × ℂ => deriv (Φ p.1) p.2)
              (univ ×ˢ {z : ℂ | 1 < ‖q.eval z‖ ∧ ‖q.eval z‖ < s}) ∧
            A_poly 0 = 1 ∧
            A_poly 1 = C (1 / 2 : ℂ) *
              (C ((n : ℂ)⁻¹) * (q ^ 2 /ₘ (C ((n : ℂ)⁻¹) * q.derivative))).derivative ∧
            (∀ k : ℕ, (A_poly k).natDegree ≤ n * k ∧
              ‖(A_poly k).coeff (n * k)‖ ^ 2 =
                ((∏ i ∈ Finset.range k, ((1 + x) / 2 + (i : ℝ))) / (k.factorial : ℝ)) ^ 2) ∧
            (∀ z : ℂ, 1 < ‖q.eval z‖ → ‖q.eval z‖ < s →
              HasSum (fun k : ℕ => ‖(A_poly k).eval z‖ ^ 2 * (r ^ 2) ^ k)
                ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖deriv (Φ t) z‖))) := by
  classical
  intro n hn x Q hQm hQd hQc hQcrit
  let a : ℝ := (1 + x) / 2
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hQcv : ∀ z : ℂ, Q.derivative.IsRoot z → ‖Q.eval z‖ ≤ 1 := fun z hz => (hQcrit z hz).le
  let pack (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :=
    mobius_source_flow_and_parseval hn Q hQm hQd hQc hQcv
      (show 0 < (r + 1) / 2 by linarith [hr.1]) (show (r + 1) / 2 < 1 by linarith [hr.2])
  let P : ℝ → ℝ → ℂ[X] := fun r t =>
    if hr : r ∈ Ioo (0 : ℝ) 1 then
      let a_r := (pack r hr).choose
      let ρ_r : ℝ := (1 - r ^ 2) ^ (1 / (n : ℝ))
      let β_t : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
      C ((1 - r ^ 2 : ℝ) : ℂ) * (polyOf (a_r β_t)).comp (C ((ρ_r : ℝ)⁻¹ : ℂ) * X) - C (starRingEnd ℂ β_t)
    else X ^ n
  let rayPack (t : ℝ) (ht : ∀ z, Q.derivative.IsRoot z → Complex.exp ((t : ℂ) * Complex.I) * Q.eval z ≠ 1) :=
    exists_global_ode_unit_ray hn Q hQm hQd hQc hQcv (Complex.norm_exp_ofReal_mul_I t) ht
  let F : ℝ → ℂ[X] := fun t =>
    if ht : ∀ z, Q.derivative.IsRoot z → Complex.exp ((t : ℂ) * Complex.I) * Q.eval z ≠ 1 then
      polyOf ((rayPack t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose 1)
    else X ^ n
  refine ⟨F, P, ?_, ?_⟩
  · intro t ht
    let β₀ : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    have hβ₀_norm : ‖β₀‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    let R_coeff_t := (rayPack t ht).choose
    let M_t := (rayPack t ht).choose_spec.choose
    let cF := (rayPack t ht).choose_spec.choose_spec.choose
    let v := (rayPack t ht).choose_spec.choose_spec.choose_spec.choose
    let y_bnd := (rayPack t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨hRt_pos, hMt_pos, hv_spec, hmob_bd, hRt_bd, hy0, hy_bd, hy_ode, hcp0_v, hcp_bnd⟩ :=
      (rayPack t ht).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hFt_eq : F t = polyOf (y_bnd 1) := by dsimp only [F, y_bnd]; rw [dif_pos ht]
    have hFm : (F t).Monic := hFt_eq ▸ monic_polyOf (by omega : 2 ≤ n) _
    have hFd : (F t).natDegree = n := hFt_eq ▸ natDegree_polyOf (by omega : 2 ≤ n) _
    have hFc : (F t).coeff (n - 1) = 0 := hFt_eq ▸ coeff_sub_one_polyOf (by omega : 2 ≤ n) _
    refine ⟨hFm, hFd, ?_, ?_⟩
    · intro z hz
      have hQ_eq : polyOf (coeffsOf n Q) = Q := polyOf_coeffsOf (by omega : 2 ≤ n) hQm hQd hQc
      obtain ⟨cQ, hcQ⟩ := exists_roots_prod_of_monic
        (monic_monicDeriv (by omega : 2 ≤ n) hQm hQd) (natDegree_monicDeriv (by omega : 2 ≤ n) hQm hQd)
      have hprod_Q := critPolyOfPoly_eq_prod (by omega : 2 ≤ n) hQm hQd hcQ
      have hmdQ_zero : (monicDeriv n Q).eval z = 0 := by rw [monicDeriv, eval_mul, eval_C, hz, mul_zero]
      rw [hcQ, eval_prod, Finset.prod_eq_zero_iff] at hmdQ_zero
      obtain ⟨i₀, _, hi₀⟩ := hmdQ_zero
      have hz_eq : z = cQ i₀ := sub_eq_zero.mp (by simpa using hi₀)
      have hcpQ_zero : (critPoly (coeffsOf n Q)).eval (Q.eval z) = 0 := by
        change (critPolyOfPoly n (polyOf (coeffsOf n Q))).eval (Q.eval z) = 0
        rw [hQ_eq, hprod_Q, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hz_eq])
      rw [hcp0_v, eval_prod, Finset.prod_eq_zero_iff] at hcpQ_zero
      obtain ⟨j₀, _, hj₀⟩ := hcpQ_zero
      have hQz_eq : Q.eval z = v j₀ := by
        have h1 := sub_eq_zero.mp (by simpa using hj₀)
        change Q.eval z = mobiusValC β₀ (v j₀) 0 at h1
        simpa [mobiusValC] using h1
      let w₀ : ℂ := mobiusValC β₀ (v j₀) 1
      obtain ⟨cA, hcA⟩ := exists_roots_prod_of_monic
        (monic_monicDeriv (by omega : 2 ≤ n) hFm hFd) (natDegree_monicDeriv (by omega : 2 ≤ n) hFm hFd)
      have hprod_F := critPolyOfPoly_eq_prod (by omega : 2 ≤ n) hFm hFd hcA
      have hw₀_zero : (critPoly (y_bnd 1)).eval w₀ = 0 := by
        rw [hcp_bnd, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by change (X - C (mobiusValC β₀ (v j₀) 1)).eval w₀ = 0; simp [w₀])
      have hw₀_F : (critPolyOfPoly n (F t)).eval w₀ = 0 := by
        change (critPolyOfPoly n (polyOf (y_bnd 1))).eval w₀ = 0 at hw₀_zero
        rwa [← hFt_eq] at hw₀_zero
      rw [hprod_F, eval_prod, Finset.prod_eq_zero_iff] at hw₀_F
      obtain ⟨i₁, _, hi₁⟩ := hw₀_F
      have hw₀_eq : (F t).eval (cA i₁) = w₀ := (sub_eq_zero.mp (by simpa using hi₁)).symm
      have hcA_root : (F t).derivative.IsRoot (cA i₁) := by
        have h1 : (monicDeriv n (F t)).eval (cA i₁) = 0 := by
          rw [hcA, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp)
        rw [monicDeriv, eval_mul, eval_C] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      refine ⟨cA i₁, hcA_root, ?_⟩
      rw [hw₀_eq]
      dsimp only [w₀, mobiusValC, β₀]
      rw [Complex.ofReal_one, one_mul, hQz_eq]
    · intro k
      have hrem_cont : Continuous (remCoeffs (n := n)) := (differentiable_remCoeffs (by omega)).continuous
      obtain ⟨L_rem, hL_rem⟩ := (isCompact_closedBall (0 : Fin (n - 1) → ℂ) R_coeff_t).exists_bound_of_continuousOn
        hrem_cont.continuousOn
      obtain ⟨K_rem, hK_rem⟩ := lipschitzOnWith_closedBall_of_contDiff
        (contDiff1_remCoeffs (by omega)) (0 : Fin (n - 1) → ℂ) R_coeff_t
      let K_pos : ℝ≥0 := max K_rem 1
      have hK_pos_ne : (K_pos : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ (K_pos : ℝ) := le_max_right (K_rem : ℝ) 1
        linarith
      have hK_lip : LipschitzOnWith K_pos (fun x => β₀ • remCoeffs (n := n) x) (closedBall (0 : Fin (n - 1) → ℂ) R_coeff_t) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, hβ₀_norm, one_mul]
        have hl := hK_rem.dist_le_mul x hx y hy
        rw [dist_eq_norm, dist_eq_norm] at hl
        exact hl.trans (mul_le_mul_of_nonneg_right (le_max_left (K_rem : ℝ) 1) (norm_nonneg _))
      let a_seq : ℝ → Fin (n - 1) → ℂ := fun r =>
        if hr : r ∈ Ioo (0 : ℝ) 1 then (pack r hr).choose ((r : ℂ) * β₀) else coeffsOf n Q
      have ha_seq_bd : ∀ r : ℝ, (hr : r ∈ Ioo (0 : ℝ) 1) →
          ‖y_bnd 1 - a_seq r‖ ≤ (max L_rem 0 * (1 - r)) / (K_pos : ℝ) * (Real.exp (K_pos : ℝ) - 1) := by
        intro r hr
        let a_r := (pack r hr).choose
        obtain ⟨ha0_r, ha_ray_r, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          (pack r hr).choose_spec.choose_spec.choose_spec
        let β_r : ℂ := (r : ℂ) * β₀
        let R₀_r : ℝ := (r + 1) / 2
        have hβr_cb : β_r ∈ closedBall (0 : ℂ) R₀_r := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hβ₀_norm, mul_one]
          dsimp [R₀_r]; linarith [hr.2]
        let y_r : ℝ → Fin (n - 1) → ℂ := fun s => a_r ((s : ℂ) * β_r)
        have hyr0 : y_r 0 = coeffsOf n Q := by dsimp [y_r]; simpa using ha0_r
        have hyr_ode : ∀ s ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt y_r (β_r • remCoeffs (y_r s)) (Icc 0 1) s := ha_ray_r β_r hβr_cb
        have hden_r : ∀ j : Fin (n - 1), ∀ s ∈ Icc (0 : ℝ) 1, 1 - (s : ℂ) * β_r * v j ≠ 0 := fun j s hs =>
          (hmob_bd r ⟨hr.1.le, hr.2.le⟩ s hs j).1
        have hmb_r : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin (n - 1), ‖mobiusValC β_r (v j) s‖ ≤ M_t := fun s hs j =>
          (hmob_bd r ⟨hr.1.le, hr.2.le⟩ s hs j).2
        have hcp_r := critPoly_eq_mobius_of_complex_ode_unit (by omega) zero_le_one le_rfl
          (fun s hs => (hyr_ode s hs).continuousWithinAt) hyr_ode hden_r (by rw [hyr0]; dsimp only [v]; simpa [mobiusValC] using hcp0_v)
        have hyr_bd : ∀ s ∈ Icc (0 : ℝ) 1, ‖y_r s‖ ≤ R_coeff_t := fun s hs =>
          hRt_bd _ (critVals_bound_of_critPoly_eq_mobius_unit (by omega) (hmb_r s hs) (hcp_r s hs))
        have hc1 : ContinuousOn y_bnd (Icc 0 1) := fun s hs => (hy_ode s hs).continuousWithinAt
        have hc2 : ContinuousOn y_r (Icc 0 1) := fun s hs => (hyr_ode s hs).continuousWithinAt
        have hd1 : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y_bnd (β₀ • remCoeffs (y_bnd s)) (Ici s) s := by
          intro s hs
          have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici s] s := by
            refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hs.2, ?_⟩
            rintro u ⟨hu1, hu2⟩; exact ⟨le_trans hs.1 hu2, le_of_lt hu1⟩
          exact (hy_ode s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hnhds
        have hd2 : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt y_r (β_r • remCoeffs (y_r s)) (Ici s) s := by
          intro s hs
          have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici s] s := by
            refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hs.2, ?_⟩
            rintro u ⟨hu1, hu2⟩; exact ⟨le_trans hs.1 hu2, le_of_lt hu1⟩
          exact (hyr_ode s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hnhds
        have hmem1 : ∀ s ∈ Ico (0 : ℝ) 1, y_bnd s ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff_t := fun s hs =>
          mem_closedBall_zero_iff.mpr (hy_bd s (Ico_subset_Icc_self hs))
        have hmem2 : ∀ s ∈ Ico (0 : ℝ) 1, y_r s ∈ closedBall (0 : Fin (n - 1) → ℂ) R_coeff_t := fun s hs =>
          mem_closedBall_zero_iff.mpr (hyr_bd s (Ico_subset_Icc_self hs))
        have herr : ∀ s ∈ Ico (0 : ℝ) 1,
            dist (β_r • remCoeffs (y_r s)) (β₀ • remCoeffs (y_r s)) ≤ max L_rem 0 * (1 - r) := by
          intro s hs
          rw [dist_eq_norm, ← sub_smul, norm_smul]
          have hβ_diff : ‖β_r - β₀‖ = 1 - r := by
            have heq : β_r - β₀ = ((r - 1 : ℝ) : ℂ) * β₀ := by dsimp [β_r]; push_cast; ring
            rw [heq, norm_mul, Complex.norm_real, hβ₀_norm, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith [hr.2])]
            ring
          rw [hβ_diff, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hL_rem _ (hmem2 s hs)).trans (le_max_left _ _)) (by linarith [hr.2])
        have hdist := dist_le_of_approx_trajectories_ODE_of_mem (δ := 0) (εf := 0) (v := fun _ x => β₀ • remCoeffs x)
          (s := fun _ => closedBall 0 R_coeff_t) (fun _ _ => hK_lip)
          hc1 hd1 (fun _ _ => (dist_self _).le) hmem1
          hc2 hd2 herr hmem2 (by change dist (y_bnd 0) (y_r 0) ≤ 0; dsimp only [y_bnd]; rw [hy0, hyr0, dist_self])
        have h1 := hdist 1 (right_mem_Icc.mpr zero_le_one)
        rw [gronwallBound_of_K_ne_0 hK_pos_ne] at h1
        dsimp only at h1
        rw [sub_zero, zero_mul, zero_add, zero_add, mul_one, dist_eq_norm] at h1
        have ha_eq1 : y_r 1 = a_seq r := by dsimp [y_r, a_seq, a_r, β_r]; rw [dif_pos hr, one_mul]
        rwa [ha_eq1] at h1
      have ha_tend : Tendsto a_seq (nhdsWithin 1 (Iio 1)) (𝓝 (y_bnd 1)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let C_g : ℝ := max L_rem 0 / (K_pos : ℝ) * (Real.exp (K_pos : ℝ) - 1)
        have hC_nn : 0 ≤ C_g := by
          have : 0 ≤ Real.exp (K_pos : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
          positivity
        let δ : ℝ := min (1 / 2) (ε / (2 * (C_g + 1)))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds 1 hδ_pos] with r hr_ball hr_lt1
        have hr_mem : r ∈ Ioo (0 : ℝ) 1 := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr_ball
          have h1 : δ ≤ 1 / 2 := min_le_left _ _
          exact ⟨by linarith, hr_lt1⟩
        have hr_sub : 1 - r < δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hr_mem.2])] at hr_ball
          linarith
        have hbd := ha_seq_bd r hr_mem
        have halg : (max L_rem 0 * (1 - r)) / (K_pos : ℝ) * (Real.exp (K_pos : ℝ) - 1) = C_g * (1 - r) := by
          dsimp [C_g]; ring
        rw [halg] at hbd
        rw [dist_comm, dist_eq_norm]
        calc ‖y_bnd 1 - a_seq r‖ ≤ C_g * (1 - r) := hbd
          _ ≤ (C_g + 1) * (1 - r) := mul_le_mul_of_nonneg_right (by linarith) (by linarith [hr_mem.2])
          _ < (C_g + 1) * δ := mul_lt_mul_of_pos_left hr_sub (by positivity)
          _ ≤ (C_g + 1) * (ε / (2 * (C_g + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : (C_g + 1) ≠ 0)]
          _ < ε := half_lt_self hε
      have hc_tend : Tendsto (fun r => (polyOf (a_seq r)).coeff k) (nhdsWithin 1 (Iio 1)) (𝓝 ((F t).coeff k)) := by
        rw [hFt_eq]
        exact ((contDiff_polyOf_coeff (by omega : 2 ≤ n) k).continuous.continuousAt.tendsto.comp ha_tend)
      refine hc_tend.congr' ?_
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr0 hr1
      have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
      have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      let ρ_r : ℝ := (1 - r ^ 2) ^ (1 / (n : ℝ))
      have hρr_pos : 0 < ρ_r := Real.rpow_pos_of_pos h1r2_pos _
      let a_r := (pack r hr).choose
      let β_r : ℂ := (r : ℂ) * β₀
      have hconj : starRingEnd ℂ β_r = (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by
        dsimp only [β_r, β₀]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; congr 1; ring
      have hx_eq : (((1 - r ^ 2) ^ x : ℝ) : ℂ) = (ρ_r : ℂ) := rfl
      have hPt : P r t = C ((1 - r ^ 2 : ℝ) : ℂ) * (polyOf (a_r β_r)).comp (C ((ρ_r : ℝ)⁻¹ : ℂ) * X) -
          C (starRingEnd ℂ β_r) := by simp only [P, dif_pos hr, β_r, β₀]; rfl
      have ha_seq_eq : a_seq r = a_r β_r := by dsimp [a_seq]; rw [dif_pos hr]
      have hpoly_eq : C ((1 - r ^ 2 : ℂ)⁻¹) *
          ((P r t).comp (C (((1 - r ^ 2) ^ x : ℝ) : ℂ) * X) + C ((r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I))) =
          polyOf (a_seq r) := by
        rw [ha_seq_eq, hPt, hx_eq, hconj, sub_comp, mul_comp, C_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp,
          ← mul_assoc, ← C_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρr_pos.ne'), C_1,
          one_mul, comp_X, sub_add_cancel, ← mul_assoc, ← C_mul]
        have h1r2_c_ne : (1 - (r : ℂ) ^ 2) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr h1r2_pos.ne'
        have hinv_c : ((1 - r ^ 2 : ℂ)⁻¹ * ((1 - r ^ 2 : ℝ) : ℂ)) = 1 := by
          push_cast; exact inv_mul_cancel₀ h1r2_c_ne
        rw [hinv_c, C_1, one_mul]
      simpa using congrArg (fun p : ℂ[X] => p.coeff k) hpoly_eq.symm
  · intro r hr
    let R₀ : ℝ := (r + 1) / 2
    have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [hr.1]
    have hR₀_lt1 : R₀ < 1 := by dsimp [R₀]; linarith [hr.2]
    have hr_lt_R₀ : r < R₀ := by dsimp [R₀]; linarith [hr.2]
    let s : ℝ := (1 + R₀⁻¹) / 2
    have hs_gt1 : 1 < s := by
      have : 1 < R₀⁻¹ := by rw [← one_div]; exact (one_lt_div hR₀_pos).mpr hR₀_lt1
      dsimp [s]; linarith
    have hRs : R₀ * s < 1 := by
      have hmul : R₀ * s = (R₀ + 1) / 2 := by dsimp [s]; field_simp [hR₀_pos.ne']
      rw [hmul]; linarith
    have hrs : r * s < 1 := (mul_lt_mul_of_pos_right hr_lt_R₀ (zero_lt_one.trans hs_gt1)).trans hRs
    let a_r := (pack r hr).choose
    let Φ_r := (pack r hr).choose_spec.choose
    let A_poly := (pack r hr).choose_spec.choose_spec.choose
    obtain ⟨ha0, ha_ray, ha_diff, ha_cont, hcrit_w, hΦ_inj, hΦ_eval, hΦ_diff, hderiv_Φ_cont,
        hA0_eq1, hA1_eq, hA_deg_lead, hparseval_z⟩ :=
      (pack r hr).choose_spec.choose_spec.choose_spec
    let ρ_r : ℝ := (1 - r ^ 2) ^ (1 / (n : ℝ))
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hρr_pos : 0 < ρ_r := Real.rpow_pos_of_pos h1r2_pos _
    have hρr_pow : ρ_r ^ n = 1 - r ^ 2 := by
      dsimp only [ρ_r]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1r2_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn0.ne'), Real.rpow_one]
    have hβ_mem_ball : ∀ t : ℝ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ ball (0 : ℂ) R₀ := fun t => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_lt_R₀
    have hβ_mem_cb : ∀ t : ℝ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) R₀ := fun t =>
      ball_subset_closedBall (hβ_mem_ball t)
    have ⟨hP_props, hP_coeff_cont⟩ := mobius_P_props hn Q hQcv hr hρr_pos hρr_pow ha_cont hβ_mem_cb hcrit_w
      (P r) (fun t => by simp only [P, dif_pos hr]; rfl)
    refine ⟨fun t => ⟨(hP_props t).1, (hP_props t).2.1, (hP_props t).2.2.2⟩,
      fun m => hP_coeff_cont m, s, (fun t z => Φ_r ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) z), A_poly,
      hs_gt1, hrs, ?_, ?_, ?_, ?_, hA0_eq1, hA1_eq, ?_, ?_⟩
    · intro t; exact hΦ_inj _ (hβ_mem_cb t)
    · intro t z hz
      let β_t : ℂ := (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
      have hβ_norm : ‖β_t‖ = r := by simp [β_t, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I]
      have hden_ne : 1 - β_t * Q.eval z ≠ 0 := fun h0 => by
        have h1 : (1 : ℂ) = β_t * Q.eval z := sub_eq_zero.mp h0
        have hprod : ‖β_t * Q.eval z‖ < 1 := by
          rw [norm_mul, hβ_norm]; calc r * ‖Q.eval z‖ ≤ R₀ * ‖Q.eval z‖ := mul_le_mul_of_nonneg_right hr_lt_R₀.le (norm_nonneg _)
            _ < R₀ * s := mul_lt_mul_of_pos_left hz hR₀_pos
            _ < 1 := hRs
        rw [← h1, norm_one] at hprod; nlinarith [hR₀_pos, hs_gt1, hRs]
      have hconj_β : starRingEnd ℂ β_t = (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) := by
        dsimp only [β_t]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; congr 1; ring
      have hbu : β_t * starRingEnd ℂ β_t = ((r ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ_norm]
      simp only [P, dif_pos hr, eval_sub, eval_mul, eval_C, eval_comp, eval_X]
      have hx_eq : (((1 - r ^ 2) ^ x : ℝ) : ℂ) = (ρ_r : ℂ) := rfl
      rw [hx_eq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hρr_pos.ne'), one_mul,
        hΦ_eval β_t (hβ_mem_cb t) z hz, ← hconj_β]
      change ((1 - r ^ 2 : ℝ) : ℂ) * (Q.eval z / (1 - β_t * Q.eval z)) - starRingEnd ℂ β_t =
        (Q.eval z - starRingEnd ℂ β_t) / (1 - β_t * Q.eval z)
      rw [eq_div_iff hden_ne, sub_mul, mul_assoc ((1 - r ^ 2 : ℝ) : ℂ), div_mul_cancel₀ _ hden_ne]
      calc ((1 - r ^ 2 : ℝ) : ℂ) * Q.eval z - starRingEnd ℂ β_t * (1 - β_t * Q.eval z)
          = Q.eval z - ((r ^ 2 : ℝ) : ℂ) * Q.eval z - starRingEnd ℂ β_t + (β_t * starRingEnd ℂ β_t) * Q.eval z := by
              push_cast; ring
        _ = Q.eval z - starRingEnd ℂ β_t := by rw [hbu]; ring
    · intro t z hz1 hzs; exact hΦ_diff _ (hβ_mem_ball t) z hz1 hzs
    · have hc_p : Continuous (fun p : ℝ × ℂ => ((r : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I), p.2)) :=
        (continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).prodMk continuous_snd
      have hmap : MapsTo (fun p : ℝ × ℂ => ((r : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I), p.2))
          (univ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s})
          (ball (0 : ℂ) R₀ ×ˢ {z : ℂ | 1 < ‖Q.eval z‖ ∧ ‖Q.eval z‖ < s}) := fun ⟨t, z⟩ hp =>
        ⟨hβ_mem_ball t, hp.2⟩
      exact hderiv_Φ_cont.comp hc_p.continuousOn hmap
    · intro k
      refine ⟨(hA_deg_lead k).1, ?_⟩
      rw [(hA_deg_lead k).2]
      have hpoch_real : pochC ((1 + 1 / (n : ℂ)) / 2) k = (((∏ i ∈ Finset.range k, (a + (i : ℝ))) : ℝ) : ℂ) := by
        rw [pochC_eq_prod]; push_cast
        exact Finset.prod_congr rfl fun i _ => by dsimp only [a, x]; push_cast; ring
      rw [hpoch_real, norm_div, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => by dsimp [a, x]; positivity)]
    · intro z hz1 hzs; exact hparseval_z hr.1 hr_lt_R₀ z hz1 hzs

end Erdos114NewParsevalH1

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  Erdos114NewParsevalH1.h1_main
