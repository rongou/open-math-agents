import OMAStatements.S_oeis_a374603
import Mathlib

section

/- The zero-count definitions are adapted from the Formal Conjectures authors.
The Jensen estimate is due to @senamakel, PR #23902 in lefttosolve2/open-math-agents.
This adaptation inlines its dependencies and specializes the estimate to positive heights.
-/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the 'License');
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an 'AS IS' BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
namespace Complex

/-- The multiplicity-weighted count of zeros of `f : ℂ → ℂ` in `S : Set ℂ`, summing
`analyticOrderNatAt f s` over `s ∈ S`. Points where `f s ≠ 0` or `f` is not analytic contribute
`0`. -/
noncomputable def zeroCountOn (f : ℂ → ℂ) (S : Set ℂ) : ℕ :=
  ∑ᶠ s ∈ S, analyticOrderNatAt f s
theorem analyticOrderNatAt_eq_zero_of_ne_zero {f : ℂ → ℂ} {s : ℂ} (h : f s ≠ 0) :
    analyticOrderNatAt f s = 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr h)]
end Complex

/-! # N(T) = O(T log T) for the zeros of zeta in the critical strip

Riemann xi, written as s (s - 1) Lambda_0(s) + 1, is entire with xi(0) = 1, and its growth is
at most exp(C |s| log |s|): the Mellin integrand of the theta kernel is bounded by a factorial.
Jensen's formula on the discs of radius r and 2r around 0 then bounds the zeros of xi in
|s| <= r by A r log r. Away from the trivial zeros, zeta and xi vanish to the same order, and
the strip 0 <= Re s <= 1, 0 < Im s <= T lies in the disc of radius T + 1. -/

namespace OMA.DH2
section

open Real

def LogGrowth (F : ℂ → ℂ) : Prop :=
  ∃ K a b : ℝ, 0 ≤ a ∧ 3 ≤ b ∧ ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))

lemma one_le_log_of_three_le {u : ℝ} (hu : 3 ≤ u) : 1 ≤ log u := by
  have h3 : exp 1 < 3 := lt_of_lt_of_le exp_one_lt_d9 (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  linarith

lemma ulogu_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : u * log u ≤ v * log v :=
  mul_le_mul huv (log_le_log (by linarith) huv) (log_nonneg hu) (by linarith)

lemma expo_mono {a a' b b' y y' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 3 ≤ b) (hy : 0 ≤ y)
    (hle : y + b ≤ y' + b') :
    a * ((y + b) * log (y + b)) ≤ a' * ((y' + b') * log (y' + b')) := by
  have h1 : 1 ≤ log (y + b) := one_le_log_of_three_le (by linarith)
  have h2 : (y + b) * log (y + b) ≤ (y' + b') * log (y' + b') :=
    ulogu_mono (by linarith) hle
  have h3 : 0 ≤ (y' + b') * log (y' + b') := by nlinarith
  exact mul_le_mul haa h2 (by nlinarith) (ha.trans haa)

lemma LogGrowth.nonneg_K {F : ℂ → ℂ} {K a b : ℝ}
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (exp_pos _)

lemma LogGrowth.mono {F : ℂ → ℂ} {K a b : ℝ} (ha : 0 ≤ a) (hb : 3 ≤ b)
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) {a' b' : ℝ} (haa : a ≤ a')
    (hbb : b ≤ b') : ∀ s, ‖F s‖ ≤ K * exp (a' * ((‖s‖ + b') * log (‖s‖ + b'))) := by
  intro s
  refine (h s).trans (mul_le_mul_of_nonneg_left ?_ (LogGrowth.nonneg_K h))
  exact exp_le_exp.2 (expo_mono ha haa hb (norm_nonneg _) (by linarith))

lemma LogGrowth.congr {F G : ℂ → ℂ} (hF : LogGrowth F) (h : ∀ s, F s = G s) : LogGrowth G := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  exact ⟨K, a, b, ha, hb, fun s => h s ▸ hK s⟩

lemma LogGrowth.const (c : ℂ) : LogGrowth (fun _ => c) :=
  ⟨‖c‖, 0, 3, le_rfl, le_rfl, fun s => by simp⟩

lemma LogGrowth.add {F G : ℂ → ℂ} (hF : LogGrowth F) (hG : LogGrowth G) :
    LogGrowth (fun s => F s + G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K + K', max a a', max b b', le_max_of_le_left ha, le_max_of_le_left hb, fun s => ?_⟩
  have h1 := LogGrowth.mono ha hb hK (le_max_left a a') (le_max_left b b') s
  have h2 := LogGrowth.mono ha' hb' hK' (le_max_right a a') (le_max_right b b') s
  calc ‖F s + G s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

lemma LogGrowth.mul {F G : ℂ → ℂ} (hF : LogGrowth F) (hG : LogGrowth G) :
    LogGrowth (fun s => F s * G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K * K', a + a', max b b', add_nonneg ha ha', le_max_of_le_left hb, fun s => ?_⟩
  have h1 := LogGrowth.mono ha hb hK le_rfl (le_max_left b b') s
  have h2 := LogGrowth.mono ha' hb' hK' le_rfl (le_max_right b b') s
  rw [norm_mul]
  calc ‖F s‖ * ‖G s‖ ≤ _ := mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (LogGrowth.nonneg_K hK) (exp_pos _).le)
    _ = _ := by rw [add_mul a a', exp_add]; ring

lemma LogGrowth.comp {F : ℂ → ℂ} (hF : LogGrowth F) {g : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ s, ‖g s‖ ≤ ‖s‖ + d) : LogGrowth (fun s => F (g s)) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  refine ⟨K, a, b + d, ha, by linarith, fun s => (hK (g s)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (LogGrowth.nonneg_K hK)
  exact expo_mono ha le_rfl hb (norm_nonneg _) (by linarith [hg s])

end
section

open Real Set MeasureTheory
open scoped Nat

lemma exp_neg_le_factorial_mul {y : ℝ} (hy : 0 < y) (m : ℕ) : exp (-y) ≤ m ! * y⁻¹ ^ m := by
  have h := pow_div_factorial_le_exp (x := y) (hx := hy.le) (n := m)
  have hpos : 0 < y ^ m / m ! := by positivity
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (y ^ m / m !)⁻¹ := inv_anti₀ hpos h
    _ = m ! * y⁻¹ ^ m := by rw [inv_div, inv_pow, div_eq_mul_inv]

noncomputable def domFun : ℝ → ℝ :=
  (Ioc 0 1).indicator (fun _ => (1 : ℝ)) + (Ioi 1).indicator (fun t => t ^ (-2 : ℝ))

lemma integrableOn_domFun : IntegrableOn domFun (Ioi 0) := by
  have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (h1.add h2).integrableOn

lemma integrand_bound (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * domFun t := by
  have hsre : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
  have hk := P.hk
  have hA : 0 ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by positivity
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  · -- `0 < t < 1`: use the functional equation
    have hdom : domFun t = 1 := by
      simp [domFun, indicator, ht, h1.le, not_lt.2 h1.le]
    rw [hdom, mul_one]
    have hfm : P.f_modif t = (P.ε * ((1 / t) ^ P.k : ℝ)) • (P.g (1 / t) - P.g₀) := by
      have hfe := P.h_feq (1 / t) (by simpa using ht)
      rw [one_div_one_div] at hfe
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator, mem_Ioi, mem_Ioo, ht, h1,
        and_self, ite_true, not_lt.2 h1.le, ite_false, zero_add, hfe, smul_sub]
      congr 2
      rw [one_div, inv_rpow ht.le, rpow_neg ht.le]
    have h1t : 1 < 1 / t := by rw [lt_one_div one_pos ht, div_one]; exact h1
    rw [hfm, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hgb := hg (1 / t) h1t
    have he := exp_neg_le_factorial_mul (show 0 < p * (1 / t) by positivity) m
    rw [neg_mul] at hgb
    have hcalc : t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m) ≤ 1 := by
      rw [one_div, inv_inv, inv_rpow ht.le, ← rpow_neg ht.le, ← rpow_natCast,
        ← rpow_add ht, ← rpow_add ht]
      apply rpow_le_one ht.le h1.le
      have := neg_abs_le s.re
      linarith
    calc t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * (C * (m ! * (p * (1 / t))⁻¹ ^ m))) := by
          gcongr
          exact hgb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * ‖P.ε‖ * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m)) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * ‖P.ε‖ * m ! * p⁻¹ ^ m * 1 := by gcongr
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by
          rw [mul_one]; gcongr; exact le_max_right _ _
  · have h0 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg hA (by simp [domFun])
  · -- `t > 1`
    have hdom : domFun t = t ^ (-2 : ℝ) := by
      simp [domFun, indicator, h1, not_le.2 h1]
    rw [hdom]
    have hfm : P.f_modif t = P.f t - P.f₀ := by
      simp [WeakFEPair.f_modif, indicator, h1, not_lt.2 h1.le]
    rw [hfm]
    have he := exp_neg_le_factorial_mul (show 0 < p * t by positivity) m
    have hfb := hf t h1
    rw [neg_mul] at hfb
    have ht0 : 0 < t := ht
    have hcalc : t ^ (s.re - 1) * t⁻¹ ^ m ≤ t ^ (-2 : ℝ) := by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg ht.le, ← rpow_add ht]
      apply rpow_le_rpow_of_exponent_le h1.le
      have := le_abs_self s.re
      linarith
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖
        ≤ t ^ (s.re - 1) * (C * (m ! * (p * t)⁻¹ ^ m)) := by
          gcongr
          exact hfb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * 1 * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * t⁻¹ ^ m) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * t ^ (-2 : ℝ) := by
          gcongr
          exact le_max_left _ _

lemma Λ₀_bound (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) :
    ‖P.Λ₀ s‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * ∫ t in Ioi 0, domFun t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrableOn_domFun.const_mul _) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t ht => integrand_bound P hp hC hf hg s m hm t ht)

theorem Λ₀_logGrowth (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t)) : LogGrowth P.Λ₀ := by
  set I0 := ∫ t in Ioi 0, domFun t
  set Q := max 1 p⁻¹
  have hQ : 1 ≤ Q := le_max_left _ _
  have hk := P.hk
  set b := P.k + 5
  refine ⟨C * max 1 ‖P.ε‖ * I0, 1 + log Q, b, by linarith [log_nonneg hQ], by linarith,
    fun s => ?_⟩
  set m := ⌈‖s‖ + P.k + 1⌉₊
  have hm : ‖s‖ + P.k + 1 ≤ m := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ ‖s‖ + b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ‖s‖ + P.k + 1 by positivity)
    linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith [norm_nonneg s]
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi (fun t _ => by
    simp only [domFun, Pi.add_apply]
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun t ht => rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _) _))
  refine (Λ₀_bound P hp hC hf hg s m hm).trans ?_
  have hfac : (m ! : ℝ) * p⁻¹ ^ m ≤ exp ((1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b))) := by
    have h1 : (m ! : ℝ) * p⁻¹ ^ m ≤ ((m : ℝ) * Q) ^ m := by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact le_max_right _ _
    have h2 : ((m : ℝ) * Q) ^ m = exp (m * log (m * Q)) := by
      rw [← log_pow, exp_log (by positivity)]
    have hL : 1 ≤ log (‖s‖ + b) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have hlogQ : 0 ≤ log Q := log_nonneg hQ
    have h3 : (m : ℝ) * log (m * Q) ≤ (1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b)) := by
      rw [log_mul (by positivity) (by positivity)]
      have e1 : (m : ℝ) * log m ≤ (‖s‖ + b) * log (‖s‖ + b) := ulogu_mono hm1 hm'
      have e2 : (m : ℝ) * log Q ≤ (‖s‖ + b) * log (‖s‖ + b) * log Q := by
        have : (m : ℝ) ≤ (‖s‖ + b) * log (‖s‖ + b) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hlogQ
      nlinarith
    rw [h2] at h1
    exact h1.trans (exp_le_exp.2 h3)
  have hE : 0 ≤ C * max 1 ‖P.ε‖ := by positivity
  calc C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * I0 = C * max 1 ‖P.ε‖ * I0 * (m ! * p⁻¹ ^ m) := by ring
    _ ≤ _ := by gcongr

end

section

open Real Set Filter Asymptotics HurwitzZeta

lemma exp_bound_of_isBigO {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) {p : ℝ} (hp : 0 ≤ p)
    (h : F =O[atTop] fun x => exp (-p * x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 1 < t → |F t| ≤ C * exp (-p * t) := by
  obtain ⟨c, hc'⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hc'
  set T' := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T')).exists_bound_of_continuousOn
    (hc.mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0 * exp (p * T')), by positivity, fun t ht => ?_⟩
  rcases le_total T' t with h1 | h1
  · have := hT t ((le_max_left _ _).trans h1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h2 := hM t ⟨ht.le, h1⟩
    rw [Real.norm_eq_abs] at h2
    calc |F t| ≤ max M 0 := h2.trans (le_max_left _ _)
      _ ≤ max M 0 * (exp (p * T') * exp (-p * t)) := by
          refine le_mul_of_one_le_right (le_max_right _ _) ?_
          rw [← exp_add, one_le_exp_iff]
          nlinarith
      _ = (max M 0 * exp (p * T')) * exp (-p * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

lemma combine_bounds {f g : ℝ → ℝ} {p₁ p₂ C₁ C₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hf : ∀ t, 1 < t → f t ≤ C₁ * exp (-p₁ * t)) (hg : ∀ t, 1 < t → g t ≤ C₂ * exp (-p₂ * t)) :
    ∃ p C, 0 < p ∧ 0 ≤ C ∧ (∀ t, 1 < t → f t ≤ C * exp (-p * t)) ∧
      (∀ t, 1 < t → g t ≤ C * exp (-p * t)) := by
  refine ⟨min p₁ p₂, max C₁ C₂, lt_min hp₁ hp₂, le_max_of_le_left hC₁, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine (hf t ht).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_left p₁ p₂]
  · refine (hg t ht).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_right p₁ p₂]

lemma even_logGrowth (a : UnitAddCircle) : LogGrowth (hurwitzEvenFEPair a).Λ₀ := by
  obtain ⟨p₁, hp₁, h₁⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂, hp₂, h₂⟩ := isBigO_atTop_cosKernel_sub a
  obtain ⟨C₁, hC₁, hb₁⟩ := exp_bound_of_isBigO
    ((continuousOn_evenKernel a).sub continuousOn_const) hp₁.le h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exp_bound_of_isBigO
    ((continuousOn_cosKernel a).sub continuousOn_const) hp₂.le h₂
  obtain ⟨p, C, hp, hC, hf, hg⟩ := combine_bounds hp₁ hp₂ hC₁ hC₂ hb₁ hb₂
  refine Λ₀_logGrowth _ hp hC (fun t ht => ?_) (fun t ht => ?_)
  · have : (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀ =
        ((evenKernel a t - if a = 0 then 1 else 0 : ℝ) : ℂ) := by
      simp only [hurwitzEvenFEPair, Function.comp_apply]
      split_ifs <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hf t ht
  · have : (hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀ =
        ((cosKernel a t - 1 : ℝ) : ℂ) := by
      simp [hurwitzEvenFEPair]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hg t ht

lemma completedHurwitzZetaEven₀_logGrowth (a : UnitAddCircle) :
    LogGrowth (completedHurwitzZetaEven₀ a) := by
  refine (((even_logGrowth a).comp (g := fun s => s / 2) le_rfl (fun s => ?_)).mul
    (LogGrowth.const (1 / 2))).congr (fun s => ?_)
  · rw [norm_div, Complex.norm_two, add_zero]
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaEven₀]; ring

end
section

open Complex

noncomputable def xiZeta (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xiZeta : Differentiable ℂ xiZeta := by
  unfold xiZeta
  have := differentiable_completedZeta₀
  fun_prop

theorem xiZeta_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * completedRiemannZeta s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [xiZeta, completedRiemannZeta_eq]
  field_simp
  ring

theorem xiZeta_zero : xiZeta 0 = 1 := by simp [xiZeta]

theorem growth_of_logGrowth {F : ℂ → ℂ} (hF : LogGrowth F) :
    ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by
  obtain ⟨K, a, b, ha, hb, h⟩ := hF
  have hK : 0 ≤ K := LogGrowth.nonneg_K h
  set lb := Real.log b
  have hlb : 0 ≤ lb := Real.log_nonneg (by linarith)
  set C₀ := a * (2 * lb + 1 + 2 * b)
  set D := a * (b * (lb + 1))
  refine ⟨max (K * Real.exp D) C₀, fun s => (h s).trans ?_⟩
  set u := ‖s‖
  have hu : 0 ≤ u := norm_nonneg s
  set ℓ := Real.log (u + 2)
  have hℓ2 : (1 / 2 : ℝ) ≤ ℓ := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hℓu : ℓ ≤ u + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u + 2 by linarith); linarith
  have hL : 0 ≤ u * ℓ := by positivity
  have h1 : Real.log (u + b) ≤ lb + ℓ := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h2 : u ≤ 2 * (u * ℓ) := by nlinarith
  have key : a * ((u + b) * Real.log (u + b)) ≤ C₀ * (u * ℓ) + D := by
    have e : (u + b) * Real.log (u + b) ≤ (2 * lb + 1 + 2 * b) * (u * ℓ) + b * (lb + 1) := by
      calc (u + b) * Real.log (u + b) ≤ (u + b) * (lb + ℓ) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = lb * u + u * ℓ + b * lb + b * ℓ := by ring
        _ ≤ lb * (2 * (u * ℓ)) + u * ℓ + b * lb + b * (2 * (u * ℓ) + 1) := by
            gcongr; linarith
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left e ha
    simp only [C₀, D]; nlinarith
  calc K * Real.exp (a * ((u + b) * Real.log (u + b)))
      ≤ K * Real.exp (C₀ * (u * ℓ) + D) := by gcongr
    _ = K * Real.exp D * Real.exp (C₀ * (u * ℓ)) := by
        rw [Real.exp_add]; ring
    _ ≤ max (K * Real.exp D) C₀ * Real.exp (max (K * Real.exp D) C₀ * (u * ℓ)) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hL))
          (Real.exp_pos _).le (le_max_of_le_left (by positivity))
    _ = _ := by ring_nf

theorem xiZeta_growth :
    ∃ C : ℝ, ∀ s : ℂ, ‖xiZeta s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by

  have hid : LogGrowth (fun s : ℂ => s) := by
    refine ⟨1, 1, 3, zero_le_one, le_rfl, fun s => ?_⟩
    have h3 : 1 ≤ Real.log (‖s‖ + 3) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have := Real.add_one_le_exp ‖s‖
    have : ‖s‖ ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3) := by nlinarith [norm_nonneg s]
    have : Real.exp ‖s‖ ≤ Real.exp (1 * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith

  have h : LogGrowth xiZeta :=
    (((hid.mul (hid.add (LogGrowth.const (-1)))).mul
      (completedHurwitzZetaEven₀_logGrowth 0)).add (LogGrowth.const 1)).congr fun s => by
        simp only [xiZeta, completedRiemannZeta₀]; ring
  exact growth_of_logGrowth h

end
section

open Complex Metric Set

lemma divisor_eq_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) : MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, analyticOrderNatAt]
  cases analyticOrderAt f z with
  | top => simp
  | coe n => simp

theorem zeroCountOn_le_of_jensen {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) {S : Set ℂ} (hS : S ⊆ closedBall c r) :
    (zeroCountOn f S : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [abs_of_pos hR]
  have J := AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (M := M) (by rwa [abs_of_pos hr])
    (by rwa [abs_of_pos hr, abs_of_pos hR]) hM hf' hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at J
  set D := MeromorphicOn.divisor f (closedBall c r)
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hDfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c r)
  set F := hDfin.toFinset
  set g : ℂ → ℕ := fun s => analyticOrderNatAt f s
  have hsub : S ∩ Function.support g ⊆ (F : Set ℂ) := by
    intro s ⟨hsS, hs⟩
    simp only [Set.Finite.coe_toFinset, Function.mem_support, F]
    rw [divisor_eq_analyticOrderNatAt hfr (hS hsS)]
    exact_mod_cast hs
  have hfin : (S ∩ Function.support g).Finite := F.finite_toSet.subset hsub
  have h1 : zeroCountOn f S ≤ ∑ s ∈ F, g s := by
    unfold zeroCountOn
    rw [finsum_mem_eq_sum g hfin]
    exact Finset.sum_le_sum_of_subset (fun x hx => hsub (by simpa using hx))
  have h2 : (∑ᶠ u, D u) = ∑ u ∈ F, (g u : ℤ) := by
    rw [finsum_eq_sum_of_support_subset D (s := F) (by simp [F])]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huD : u ∈ Function.support D := by simpa [F] using hu
    exact divisor_eq_analyticOrderNatAt hfr (D.supportWithinDomain huD)
  have h3 : ((∑ᶠ u, D u : ℤ) : ℝ) = ((∑ s ∈ F, g s : ℕ) : ℝ) := by
    rw [h2]; push_cast; rfl
  calc (zeroCountOn f S : ℝ) ≤ ((∑ s ∈ F, g s : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((∑ᶠ u, D u : ℤ) : ℝ) := h3.symm
    _ ≤ _ := J

end

section

open Complex Filter Topology

lemma xiZeta_one : xiZeta 1 = 1 := by simp [xiZeta]

lemma not_analyticAt_riemannZeta_one : ¬ AnalyticAt ℂ riemannZeta 1 := by
  intro h
  have hc : Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 ((1 - 1) * riemannZeta 1)) :=
    ((continuousAt_id.sub continuousAt_const).mul h.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have := tendsto_nhds_unique hc riemannZeta_residue_one
  simp at this

lemma analyticOrderNatAt_riemannZeta_one : analyticOrderNatAt riemannZeta 1 = 0 := by
  simp [analyticOrderNatAt, analyticOrderAt_of_not_analyticAt not_analyticAt_riemannZeta_one]

lemma analyticAt_xiZeta (z : ℂ) : AnalyticAt ℂ xiZeta z :=
  differentiable_xiZeta.analyticAt z

noncomputable def zetaXiFactor (s : ℂ) : ℂ := (Gammaℝ s)⁻¹ / (s * (s - 1))

lemma riemannZeta_eq_xiZeta_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannZeta s = xiZeta s * zetaXiFactor s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [xiZeta_eq hs0 hs1, zetaXiFactor, riemannZeta_def_of_ne_zero hs0]
  field_simp

lemma analyticAt_zetaXiFactor {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    AnalyticAt ℂ zetaXiFactor ρ := by
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  refine DifferentiableOn.analyticAt (s := ({0, 1}ᶜ : Set ℂ)) ?_ (hU.mem_nhds (by simp [h0, h1]))
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  have hd : z * (z - 1) ≠ 0 := mul_ne_zero hz.1 (sub_ne_zero.mpr hz.2)
  exact ((differentiable_Gammaℝ_inv z).div (by fun_prop) hd).differentiableWithinAt

theorem analyticOrderNatAt_riemannZeta_eq_xiZeta {ρ : ℂ} (hρ : -2 < ρ.re) :
    analyticOrderNatAt riemannZeta ρ = analyticOrderNatAt xiZeta ρ := by
  by_cases h1 : ρ = 1
  · subst h1
    rw [analyticOrderNatAt_riemannZeta_one,
      Complex.analyticOrderNatAt_eq_zero_of_ne_zero (by rw [xiZeta_one]; exact one_ne_zero)]
  by_cases h0 : ρ = 0
  · subst h0
    rw [Complex.analyticOrderNatAt_eq_zero_of_ne_zero (by rw [riemannZeta_zero]; norm_num),
      Complex.analyticOrderNatAt_eq_zero_of_ne_zero (by rw [xiZeta_zero]; exact one_ne_zero)]
  have hΓ : Gammaℝ ρ ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    rcases n with _ | n
    · simp at h0
    · simp at hρ; linarith
  have hev : riemannZeta =ᶠ[𝓝 ρ] xiZeta * zetaXiFactor := by
    have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
    filter_upwards [hU.mem_nhds (by simp [h0, h1])] with s hs
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
    exact riemannZeta_eq_xiZeta_mul hs.1 hs.2
  have hfac : zetaXiFactor ρ ≠ 0 := by
    have hd : ρ * (ρ - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
    simp [zetaXiFactor, hΓ, hd]
  have hord : analyticOrderAt zetaXiFactor ρ = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr hfac)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hev,
    analyticOrderAt_mul (analyticAt_xiZeta ρ) (analyticAt_zetaXiFactor h0 h1), hord, add_zero]

theorem zeroCountOn_riemannZeta_eq_xiZeta {S : Set ℂ} (hS : ∀ s ∈ S, -2 < s.re) :
    zeroCountOn riemannZeta S = zeroCountOn xiZeta S := by
  unfold zeroCountOn
  exact finsum_mem_congr rfl fun s hs => analyticOrderNatAt_riemannZeta_eq_xiZeta (hS s hs)

end

section

open Complex Metric Set

theorem zeroCountOn_xiZeta_le :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → ∀ S : Set ℂ, S ⊆ closedBall 0 r →
      (zeroCountOn xiZeta S : ℝ) ≤ A * r * Real.log (r + 2) := by
  obtain ⟨C, hC⟩ := xiZeta_growth
  set C₀ := max C 1
  have hC₀ : 1 ≤ C₀ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log C₀ + 4 * C₀) / Real.log 2,
    div_pos (by have := Real.log_nonneg hC₀; linarith) hlog2, fun r hr S hS => ?_⟩
  have hr0 : 0 < r := by linarith
  set L := Real.log (2 * r + 2)
  set M := C₀ * Real.exp (C₀ * (2 * r) * L)
  have hL : 1 ≤ L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hM : 1 ≤ M := by
    have : 1 ≤ Real.exp (C₀ * (2 * r) * L) := Real.one_le_exp (by positivity)
    nlinarith
  have hb : ∀ z ∈ sphere (0 : ℂ) (2 * r), ‖xiZeta z‖ ≤ M := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine (hC z).trans ?_
    rw [hz]
    have hCC : C ≤ C₀ := le_max_left _ _
    have h1 : C * (2 * r) * Real.log (2 * r + 2) ≤ C₀ * (2 * r) * L := by
      have : 0 ≤ Real.log (2 * r + 2) := by linarith
      gcongr
    calc C * Real.exp (C * (2 * r) * Real.log (2 * r + 2))
        ≤ C₀ * Real.exp (C * (2 * r) * Real.log (2 * r + 2)) := by gcongr
      _ ≤ M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by linarith)
  have J := zeroCountOn_le_of_jensen (f := xiZeta) (c := 0) hr0 (by linarith : r < 2 * r) hM
    (fun z _ => analyticAt_xiZeta z) (by rw [xiZeta_zero]; exact one_ne_zero) hb hS
  rw [xiZeta_zero, norm_one, div_one, show 2 * r / r = 2 by field_simp] at J
  refine J.trans ?_
  rw [div_le_iff₀ hlog2]
  have hlogM : Real.log M = Real.log C₀ + C₀ * (2 * r) * L := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hLr : L ≤ Real.log (r + 2) + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hr2 : 1 ≤ r * Real.log (r + 2) := by
    have : 1 ≤ Real.log (r + 2) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have hl0 := Real.log_nonneg hC₀
  have hlog2' : Real.log 2 ≤ Real.log (r + 2) := Real.log_le_log (by norm_num) (by linarith)
  have e : (Real.log C₀ + 4 * C₀) / Real.log 2 * r * Real.log (r + 2) * Real.log 2
      = (Real.log C₀ + 4 * C₀) * (r * Real.log (r + 2)) := by
    field_simp
  rw [e, hlogM]
  have hL2 : L ≤ 2 * Real.log (r + 2) := by linarith
  have : C₀ * (2 * r) * L ≤ 4 * C₀ * (r * Real.log (r + 2)) := by
    have := mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ C₀ * (2 * r))
    linarith
  nlinarith

theorem zeroCountOn_riemannZeta_le_of_subset_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ S : Set ℂ,
      S ⊆ {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} →
      (zeroCountOn riemannZeta S : ℝ) ≤ C * T * Real.log T := by
  obtain ⟨A, hA, hcount⟩ := zeroCountOn_xiZeta_le
  refine ⟨9 / 2 * A, by positivity, fun T hT S hS => ?_⟩
  have hball : S ⊆ closedBall 0 (T + 1) := by
    intro s hs
    obtain ⟨h0, h1, hT'⟩ := hS hs
    rw [mem_closedBall_zero_iff]
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 1 + T := by rw [abs_of_nonneg h0]; linarith
      _ = T + 1 := by ring
  rw [zeroCountOn_riemannZeta_eq_xiZeta fun s hs => by linarith [(hS hs).1]]
  refine (hcount (T + 1) (by linarith) S hball).trans ?_
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlog3 : Real.log (T + 1 + 2) ≤ 3 * Real.log T := by
    rw [← Real.log_rpow (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    norm_num
    nlinarith [mul_le_mul hT hT (by norm_num) (by linarith : (0:ℝ) ≤ T)]
  calc A * (T + 1) * Real.log (T + 1 + 2) ≤ A * (3 / 2 * T) * (3 * Real.log T) := by
        gcongr
        · exact Real.log_nonneg (by linarith)
        · linarith
    _ = 9 / 2 * A * T * Real.log T := by ring

end

end OMA.DH2

namespace A374603Zeros

noncomputable def count (T : ℝ) : ℕ :=
  Complex.zeroCountOn riemannZeta {s | 0 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}

theorem upper :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (count T : ℝ) ≤ C * T * Real.log T := by
  obtain ⟨C, hC, h⟩ := OMA.DH2.zeroCountOn_riemannZeta_le_of_subset_strip
  exact ⟨C, hC, fun T hT => h T hT _ fun s hs =>
    ⟨hs.1, hs.2.1, by rw [abs_of_pos hs.2.2.1]; exact hs.2.2.2⟩⟩

end A374603Zeros

end

section

open Filter Set

namespace A374603Zeros

theorem eventual_predictor_ge (t p : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (h : Tendsto (fun n => p n / t n) atTop (nhds 1)) :
    ∀ᶠ n : ℕ in atTop, (t n - 1) / 2 ≤ p n := by
  have hratio : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < p n / t n :=
    h.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hratio] with n hn
  have := (lt_div_iff₀ (ht n)).mp hn
  linarith

theorem pos_of_count_pos {T : ℝ} (h : 0 < count T) : 0 < T := by
  by_contra! hT
  have hempty : {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    exact (not_lt_of_ge (hs.2.2.2.trans hT)) hs.2.2.1
  simp [count, Complex.zeroCountOn, hempty] at h

theorem eventual_count_bound (t : ℕ → ℝ) (h : ∀ n, n + 1 ≤ count (t n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ t n ∧
      (n : ℝ) + 1 ≤ C * t n * Real.log (t n) := by
  obtain ⟨C, hC, hstrip⟩ := OMA.DH2.zeroCountOn_riemannZeta_le_of_subset_strip
  have hbound (T U : ℝ) (hU : 2 ≤ U) (hTU : T ≤ U) :
      (count T : ℝ) ≤ C * U * Real.log U :=
    hstrip U hU _ fun s hs =>
      ⟨hs.1, hs.2.1, by rw [abs_of_pos hs.2.2.1]; exact hs.2.2.2.trans hTU⟩
  refine ⟨C, hC, ?_⟩
  have hcut : ∀ᶠ n : ℕ in atTop, C * 2 * Real.log 2 < (n : ℝ) + 1 :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      (eventually_gt_atTop (C * 2 * Real.log 2))
  filter_upwards [hcut] with n hn
  have hncast : (n : ℝ) + 1 ≤ (count (t n) : ℝ) := by exact_mod_cast h n
  have ht : 2 ≤ t n := by
    by_contra! hsmall
    exact (not_lt_of_ge (hncast.trans (hbound _ 2 le_rfl hsmall.le))) hn
  exact ⟨ht, hncast.trans (hbound _ _ ht le_rfl)⟩

end A374603Zeros

end

section

open Filter

namespace A374603Zeros

theorem eventual_comparison_rounded (t p : ℕ → ℝ)
    (ht : ∀ᶠ n in atTop, 2 ≤ t n)
    (h : Tendsto (fun n => p n / (round (t n) : ℝ)) atTop (nhds 1)) :
    ∀ᶠ n in atTop, (t n - 1) / 2 ≤ p n := by
  have hratio : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < p n / (round (t n) : ℝ) :=
    h.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [ht, hratio] with n hn hpn
  have hround := sub_half_lt_round (t n)
  have hpos : 0 < (round (t n) : ℝ) := by linarith
  have hmul := (lt_div_iff₀ hpos).mp hpn
  linarith

end A374603Zeros

end

section

open Filter

namespace A374603Sum

theorem eventual_inv_of_height (r t : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (hr : ∀ n, 0 < r n) (ht : ∀ n, 0 < t n)
    (hcount : ∀ᶠ n : ℕ in atTop, (n:ℝ)+1 ≤ K * t n * Real.log (t n))
    (hcomp : ∀ᶠ n : ℕ in atTop,
      (t n - 1) / 2 ≤ Real.pi * r n + Real.sqrt ((n:ℝ)+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (r n)⁻¹ ≤ C * (Real.log ((n:ℝ)+1) / ((n:ℝ)+1)) := by
  let x : ℕ → ℝ := fun n => (n:ℝ)+1
  have hx : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => Real.log (x n)) atTop atTop := Real.tendsto_log_atTop.comp hx
  have hlogSize : ∀ᶠ n : ℕ in atTop, 1/K ≤ Real.log (x n) :=
    hlog (eventually_ge_atTop (1/K))
  have hc : 0 < (1:ℝ)/(8*K) := by positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖Real.log (x n)‖ ≤ (1/(8*K)) * ‖Real.sqrt (x n)‖ := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_apply] using
      ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp_tendsto hx).bound hc
  refine ⟨4 * Real.pi * K, by positivity, ?_⟩
  change ∀ᶠ n : ℕ in atTop, (r n)⁻¹ ≤ (4 * Real.pi * K) * (Real.log (x n) / x n)
  filter_upwards [hcount, hcomp, hlogSize, hsmall, hx (eventually_ge_atTop (2:ℝ))] with n hn hncomp hln hsn hxn
  change 2 ≤ x n at hxn
  change x n ≤ K * t n * Real.log (t n) at hn
  change (t n - 1)/2 ≤ Real.pi * r n + Real.sqrt (x n) at hncomp
  have hxp : 0 < x n := by linarith
  have hl : 0 ≤ Real.log (x n) := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (x n) := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hs] at hsn
  have hsmall' : K * Real.log (x n) ≤ Real.sqrt (x n) / 8 := by
    have he : (1/(8*K))*Real.sqrt (x n) = Real.sqrt (x n)/(8*K) := by ring
    rw [he] at hsn
    have h := (le_div_iff₀ (show 0 < 8*K by positivity)).mp hsn
    nlinarith only [h]
  have hu : x n ≤ t n * (K * Real.log (x n)) := by
    rcases le_total (t n) (x n) with htx | hxt
    · calc
        x n ≤ K * t n * Real.log (t n) := hn
        _ ≤ K * t n * Real.log (x n) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (ht n) htx) (mul_nonneg hK.le (ht n).le)
        _ = _ := by ring
    · have hbase := (div_le_iff₀ hK).mp hln
      calc
        x n ≤ t n := hxt
        _ = t n * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (ht n).le
  have htsq : 8 * (Real.sqrt (x n)) ≤ t n := by
    have hb := hu.trans (mul_le_mul_of_nonneg_left hsmall' (ht n).le)
    have hmul : (8 * Real.sqrt (x n)) * Real.sqrt (x n) ≤ t n * Real.sqrt (x n) := by
      rw [mul_assoc, Real.mul_self_sqrt hxp.le]
      linarith
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.2 hxp)
  have hs1 : 1 ≤ Real.sqrt (x n) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ x n by linarith)
  have htπ : t n ≤ 4 * Real.pi * r n := by linarith
  have hw := hu.trans (mul_le_mul_of_nonneg_right htπ (mul_nonneg hK.le hl))
  rw [inv_eq_one_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (hr n) hxp).2
  nlinarith only [hw]

end A374603Sum

end

section

namespace A374603Sum

theorem log_over_le_log_sq_diff (x : ℝ) (hx : 1 ≤ x) :
    Real.log x / x ≤ Real.log (x + 1)^2 - Real.log x^2 := by
  have hx' : 0 < x := by linarith
  have hy : 0 < x + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx' hy)
  rw [Real.log_div hx'.ne' hy.ne'] at hlog
  have hid : 1 - x / (x + 1) = (1 : ℝ) / (x + 1) := by field_simp; ring
  have hdelta : (1 : ℝ) / (x+1) ≤ Real.log (x+1) - Real.log x := by
    rw [← hid]; linarith
  have hinv : (1 : ℝ) / x ≤ 2 * ((1 : ℝ) / (x+1)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hx' hy).2
    linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  calc
    _ = Real.log x * (1 / x) := by ring
    _ ≤ Real.log x * (2 * (Real.log (x+1) - Real.log x)) :=
      mul_le_mul_of_nonneg_left (hinv.trans (mul_le_mul_of_nonneg_left hdelta (by norm_num))) hl
    _ ≤ _ := by nlinarith only [sq_nonneg (Real.log (x+1) - Real.log x)]

theorem sum_log_over (N : ℕ) :
    (∑ i ∈ Finset.range N, Real.log ((i : ℝ)+1) / ((i : ℝ)+1)) ≤
      Real.log ((N : ℝ)+1)^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := log_over_le_log_sq_diff ((N : ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    linarith

theorem sum_inv_of_eventual (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (K : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, K ≤ i → (r i)⁻¹ ≤ C * (Real.log ((i : ℝ)+1) / ((i : ℝ)+1))) (N : ℕ) :
    (∑ i ∈ Finset.range N, (r i)⁻¹) ≤
      (∑ i ∈ Finset.range K, (r i)⁻¹) + C * Real.log ((N : ℝ)+1)^2 := by
  classical
  let w : ℕ → ℝ := fun i => Real.log ((i : ℝ)+1) / ((i : ℝ)+1)
  have hw (i : ℕ) : 0 ≤ w i :=
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])) (by positivity)
  calc
    _ ≤ ∑ i ∈ Finset.range N, ((if i < K then (r i)⁻¹ else 0) + C * w i) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · linarith [mul_nonneg hC (hw i)]
      · simpa [w] using h i (Nat.le_of_not_gt hi)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (sum_log_over N) hC)
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ _
        exact inv_nonneg.mpr (hr i)

end A374603Sum

end

section

open Filter

namespace A374603Sum

theorem log_index_le_of_inv (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ i : ℕ in atTop, (r i)⁻¹ ≤ C * (Real.log ((i : ℝ) + 1) / ((i : ℝ) + 1))) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ i m : ℕ,
      r i ≤ (5 : ℝ)^5 * (6 * 2^m + 1)^3 → Real.log ((i : ℝ) + 1) ≤ A + B * m := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let H : ℝ := (1 + 2 * C) * 5^5 * 7^3
  have hH : 0 < H := by dsimp [H]; positivity
  let A : ℝ := max (Real.log ((N : ℝ) + 1)) (2 * Real.log H)
  let B : ℝ := 6 * Real.log 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A, B, (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])).trans (le_max_left ..), hB, ?_⟩
  intro i m hm
  let x : ℝ := (i : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  change Real.log x ≤ A + B * (m : ℝ)
  rcases le_or_gt N i with hi | hi
  · have hsq : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
      calc
        Real.log x = Real.log ((Real.sqrt x)^2) := by rw [Real.sq_sqrt hx.le]
        _ = _ := by rw [Real.log_pow]; norm_num
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      rw [hlog]
      linarith [Real.log_le_sub_one_of_pos hsq]
    have htail : 1 / r i ≤ C * Real.log x / x := by
      simpa only [x, inv_eq_one_div, mul_div_assoc] using hN i hi
    have hprod : x ≤ (C * Real.log x) * r i :=
      by simpa only [one_mul] using (div_le_div_iff₀ (hr i) hx).1 htail
    have hsq_le : Real.sqrt x ≤ 2 * C * r i := by
      apply le_of_mul_le_mul_right _ hsq
      rw [Real.mul_self_sqrt hx.le]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hC.le) (hr i).le
      nlinarith only [hprod, this]
    have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hmp : (6 : ℝ) * 2 ^ m + 1 ≤ 7 * 2 ^ m := by linarith
    have hbound : Real.sqrt x ≤ H * (2 ^ m)^3 := calc
      Real.sqrt x ≤ 2 * C * r i := hsq_le
      _ ≤ (1 + 2 * C) * r i := mul_le_mul_of_nonneg_right (by linarith) (hr i).le
      _ ≤ (1 + 2 * C) * ((5 : ℝ)^5 * (7 * 2 ^ m)^3) := by
        gcongr
        exact hm.trans (by gcongr)
      _ = _ := by dsimp [H]; ring
    have hlog_bound := Real.log_le_log hsq hbound
    rw [Real.log_mul hH.ne' (by positivity : ((2 : ℝ)^m)^3 ≠ 0), Real.log_pow, Real.log_pow] at hlog_bound
    rw [hlog]
    dsimp [B]
    calc
      2 * Real.log (Real.sqrt x) ≤ 2 * (Real.log H + (3 : ℕ) * ((m : ℝ) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hlog_bound (by norm_num)
      _ = 2 * Real.log H + 6 * Real.log 2 * (m : ℝ) := by ring
      _ ≤ _ := add_le_add_left (show 2 * Real.log H ≤ A from le_max_right ..) _
  · have hcut : x ≤ (N : ℝ) + 1 := by
      dsimp [x]
      have hcast : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi.le
      linarith
    have hlog_le := (Real.log_le_log hx hcut).trans
      (show Real.log ((N : ℝ) + 1) ≤ A from le_max_left ..)
    exact hlog_le.trans (le_add_of_nonneg_right (by positivity))

end A374603Sum

end

section

namespace A374603Embed

def omegaCount (k : ℕ) : ℕ := k.primeFactorsList.length

def shift (k : ℕ) : ℕ := 4 + omegaCount k % 2

def numerator (k : ℕ) : ℕ := k * 5 ^ shift k

def exponent (k : ℕ) : ℕ := omegaCount k + shift k - 2

theorem omega_mul_pow_five (k j : ℕ) (hk : k ≠ 0) :
    omegaCount (k * 5 ^ j) = omegaCount k + j := by
  have h := (Nat.perm_primeFactorsList_mul hk (pow_ne_zero j (by decide : (5 : ℕ) ≠ 0))).length_eq
  simpa [omegaCount, (show Nat.Prime 5 by decide).primeFactorsList_pow] using h

theorem shift_le (k : ℕ) : shift k ≤ 5 := by
  unfold shift
  omega

theorem i2_conditions (k : ℕ) (hk : 0 < k) (hc : Nat.Coprime k 6) :
    0 < numerator k ∧ Nat.Coprime (numerator k) 6 ∧
    1 ≤ exponent k ∧ exponent k < omegaCount (numerator k) ∧
    omegaCount (numerator k) % 2 = 0 ∧
    omegaCount (3 ^ exponent k) % 2 = 0 := by
  have hh : omegaCount (numerator k) = omegaCount k + shift k :=
    omega_mul_pow_five k (shift k) hk.ne'
  have hd : omegaCount (3 ^ exponent k) = exponent k := by
    simp [omegaCount, (show Nat.Prime 3 by decide).primeFactorsList_pow]
  refine ⟨by unfold numerator; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.Coprime.mul_right hc.symm ((by decide : Nat.Coprime 6 5).pow_right _)).symm
  · unfold exponent shift
    omega
  · rw [hh]
    unfold exponent shift
    omega
  · rw [hh]
    unfold shift
    omega
  · rw [hd]
    unfold exponent shift
    omega

theorem injective_on_parity {a b : ℕ} (hpar : omegaCount a % 2 = omegaCount b % 2)
    (hnum : numerator a = numerator b) : a = b := by
  have hh : shift a = shift b := by simp [shift, hpar]
  unfold numerator at hnum
  rw [hh] at hnum
  exact Nat.mul_right_cancel (by positivity : 0 < 5 ^ shift b) hnum

noncomputable def value (k : ℕ) : ℝ := (numerator k : ℝ) / 3 ^ exponent k

theorem value_pos (k : ℕ) (hk : 0 < k) : 0 < value k := by
  have hn : (0 : ℝ) < k := by exact_mod_cast hk
  unfold value numerator
  push_cast
  positivity

theorem value_le (k : ℕ) : value k ≤ (5 : ℝ)^5 * k / 3 ^ omegaCount k := by
  have he : omegaCount k ≤ exponent k := by
    unfold exponent shift
    omega
  unfold value
  calc
    _ ≤ (numerator k : ℝ) / 3 ^ omegaCount k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) he)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold numerator
      push_cast
      rw [mul_comm ((5 : ℝ)^5)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (shift_le k)) (by positivity)

def frac (k : ℕ) (hk : 0 < k) (hc : Nat.Coprime k 6) : ℚ :=
  Rat.mk' (numerator k : ℤ) (3 ^ exponent k) (by positivity) (by
    have h6 := (i2_conditions k hk hc).2.1
    have h3 : Nat.Coprime (numerator k) 3 :=
      h6.coprime_dvd_right (by decide : 3 ∣ (6 : ℕ))
    simpa using h3.pow_right (exponent k))

theorem frac_cast (k : ℕ) (hk : 0 < k) (hc : Nat.Coprime k 6) :
    (frac k hk hc : ℝ) = value k := by
  rw [Rat.cast_def]
  change (((numerator k : ℕ) : ℤ) : ℝ) / ((3 ^ exponent k : ℕ) : ℝ) = value k
  push_cast
  rfl

theorem frac_injective_on_parity {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hca : Nat.Coprime a 6) (hcb : Nat.Coprime b 6)
    (hpar : omegaCount a % 2 = omegaCount b % 2) (he : frac a ha hca = frac b hb hcb) : a = b := by
  apply injective_on_parity hpar
  exact Int.ofNat_inj.mp (show (numerator a : ℤ) = (numerator b : ℤ) from congrArg Rat.num he)

theorem reciprocal_lower (k : ℕ) (hk : 0 < k) :
    (3:ℝ)^omegaCount k / ((5:ℝ)^5 * k) ≤ 1 / value k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply (div_le_div_iff₀ (by positivity : 0 < (5:ℝ)^5 * k) (value_pos k hk)).2
  simpa [mul_comm] using (le_div_iff₀ (by positivity : 0 < (3:ℝ)^omegaCount k)).1 (value_le k)

end A374603Embed


namespace A374603Embed

private def mulAt (p : ℕ) (i : Fin 3) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if i = 0 then (p*t.1,t.2) else if i = 1 then (t.1,p*t.2.1,t.2.2) else
    (t.1,t.2.1,p*t.2.2)

def allocate : List ℕ → Finset (ℕ × ℕ × ℕ)
  | [] => {(1,1,1)}
  | p :: ps => ((allocate ps).image (mulAt p 0) ∪ (allocate ps).image (mulAt p 1)) ∪
      (allocate ps).image (mulAt p 2)

theorem card_allocate (ps : List ℕ) : (allocate ps).card ≤ 3 ^ ps.length := by
  induction ps with
  | nil => simp [allocate]
  | cons p ps ih =>
    rw [allocate, List.length_cons, pow_succ]
    have h₀ := Finset.card_image_le (s := allocate ps) (f := mulAt p 0)
    have h₁ := Finset.card_image_le (s := allocate ps) (f := mulAt p 1)
    have h₂ := Finset.card_image_le (s := allocate ps) (f := mulAt p 2)
    have hu := Finset.card_union_le ((allocate ps).image (mulAt p 0)) ((allocate ps).image (mulAt p 1))
    have hv := Finset.card_union_le (((allocate ps).image (mulAt p 0)) ∪ ((allocate ps).image (mulAt p 1)))
      ((allocate ps).image (mulAt p 2))
    omega

theorem mem_allocate_of_prod (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime)
    (a b c : ℕ) (habc : ps.prod = a*b*c) : (a,b,c) ∈ allocate ps := by
  induction ps generalizing a b c with
  | nil =>
    have h : a*b*c=1 := habc.symm
    have hab := Nat.eq_one_of_mul_eq_one_right h
    rw [Nat.eq_one_of_mul_eq_one_right hab, Nat.eq_one_of_mul_eq_one_left hab, Nat.eq_one_of_mul_eq_one_left h]
    simp [allocate]
  | cons p ps ih =>
    have hp : p.Prime := hps p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hprod : p*ps.prod=a*b*c := habc
    have hd : p ∣ a*b*c := ⟨ps.prod,hprod.symm⟩
    rw [hp.dvd_mul, hp.dvd_mul] at hd
    rcases hd with (ha|hb)|hc
    · obtain ⟨a',rfl⟩ := ha
      have h' : ps.prod = a'*b*c := Nat.mul_left_cancel hp.pos (by simpa [Nat.mul_assoc] using hprod)
      have hh := ih ht a' b c h'
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hh,by simp [mulAt]⟩))
    · obtain ⟨b',rfl⟩ := hb
      have h' : ps.prod = a*b'*c := Nat.mul_left_cancel hp.pos (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod)
      have hh := ih ht a b' c h'
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hh,by simp [mulAt]⟩))
    · obtain ⟨c',rfl⟩ := hc
      have h' : ps.prod = a*b*c' := Nat.mul_left_cancel hp.pos (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hprod)
      have hh := ih ht a b c' h'
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hh,by simp [mulAt]⟩)

end A374603Embed


open Finset
open scoped BigOperators

namespace A374603Embed

private noncomputable def harmTerm (j : ℕ) : ℝ := 1 / ((6 : ℝ) * j + 1)

theorem harmonic_stride_lower (m : ℕ) :
    (m : ℝ) / 12 ≤ ∑ j ∈ range (2 ^ m), harmTerm j := by
  induction m with
  | zero => norm_num [harmTerm]
  | succ m ih =>
    have hpow : (2 : ℕ)^m ≤ 2^(m+1) := by rw [pow_succ]; omega
    have hcard : (Ico (2^m) (2^(m+1)) : Finset ℕ).card = 2^m := by
      rw [Nat.card_Ico, pow_succ]
      omega
    have hpoint : ∀ j ∈ Ico (2^m) (2^(m+1)),
        (1 : ℝ) / (12 * ((2^m : ℕ) : ℝ)) ≤ harmTerm j := by
      intro j hj
      have hj' := (mem_Ico.mp hj).2
      have hnat : 6*j+1 ≤ 12*(2:ℕ)^m := by rw [pow_succ] at hj'; omega
      unfold harmTerm
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast hnat
    have hblock := Finset.sum_le_sum hpoint
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hblock
    have hcancel : ((2^m : ℕ) : ℝ) * (1 / (12 * ((2^m : ℕ) : ℝ))) = (1:ℝ)/12 := by
      have hp : 0 < ((2^m : ℕ) : ℝ) := by positivity
      field_simp
    rw [hcancel] at hblock
    rw [← Finset.sum_range_add_sum_Ico harmTerm hpow, Nat.cast_succ]
    linarith only [ih, hblock]

def harmonicSet (m : ℕ) : Finset ℕ := (range (2^m)).image (fun j => 6*j+1)

theorem harmonic_image_lower (m : ℕ) :
    (m : ℝ) / 12 ≤ ∑ j ∈ harmonicSet m, (1 : ℝ) / j := by
  unfold harmonicSet
  rw [Finset.sum_image (by intro i hi j hj h; dsimp only at h; omega : Set.InjOn (fun j : ℕ => 6*j+1) (range (2^m)))]
  simpa [harmTerm] using harmonic_stride_lower m

theorem reciprocal_triple_product (s : Finset ℕ) :
    ∑ v ∈ s ×ˢ (s ×ˢ s), (1 : ℝ) / ((v.1 * v.2.1 * v.2.2 : ℕ) : ℝ) =
      (∑ a ∈ s, (1:ℝ) / a)^3 := by
  let f (a : ℕ) : ℝ := 1 / a
  have rhs : (∑ a ∈ s, f a)^3 = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a * f b * f c := by
    rw [pow_succ, pow_two, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [show (∑ a ∈ s, (1:ℝ) / a) = (∑ a ∈ s, f a) by rfl, rhs]
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  simp [f, Nat.cast_mul, one_div, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

end A374603Embed

namespace A374603Embed
open Finset

def prod3 (v : ℕ × ℕ × ℕ) := v.1 * v.2.1 * v.2.2
def cube (u : Finset ℕ) := u ×ˢ (u ×ˢ u)
def products (u : Finset ℕ) := (cube u).image prod3

theorem lower_weights (u : Finset ℕ) (hpos : ∀ k ∈ u, 0 < k) :
    (∑ a ∈ u, (1:ℝ)/a)^3 ≤
      (5:ℝ)^5 * ∑ k ∈ products u, 1 / value k := by
  classical
  have hpk (k : ℕ) (hk : k ∈ products u) : 0 < k := by
    obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := mem_image.mp hk
    have ha := hpos a (mem_product.mp ht).1
    have hb := hpos b (mem_product.mp (mem_product.mp ht).2).1
    have hc := hpos c (mem_product.mp (mem_product.mp ht).2).2
    exact Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hm : ∀ v ∈ cube u, prod3 v ∈ products u := fun v hv => mem_image_of_mem _ hv
  rw [← reciprocal_triple_product, Finset.mul_sum]
  change (∑ v ∈ cube u, (1:ℝ)/(prod3 v:ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro k hk
  let F := (cube u).filter (fun t => prod3 t = k)
  have hkpos := hpk k hk
  have hsub : F ⊆ allocate k.primeFactorsList := by
    intro t h
    rcases t with ⟨a,b,c⟩
    apply mem_allocate_of_prod _ (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
    rw [Nat.prod_primeFactorsList hkpos.ne']
    exact (mem_filter.mp h).2.symm
  have hcard : (F.card:ℝ) ≤ (3:ℝ)^omegaCount k := by
    exact_mod_cast ((Finset.card_le_card hsub).trans (card_allocate _))
  have hval := reciprocal_lower k hkpos
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hkpos
  have hv' := (div_le_iff₀ (show 0 < (5:ℝ)^5*(k:ℝ) by positivity)).mp hval
  calc
    _ = ∑ _t ∈ F, (1:ℝ)/(k:ℝ) := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_filter.mp ht).2]
    _ = (F.card:ℝ) / k := by simp [div_eq_mul_inv]
    _ ≤ (5:ℝ)^5 * (1 / value k) := by
      apply (div_le_iff₀ hk').2
      calc
        _ ≤ (3:ℝ)^omegaCount k := hcard
        _ ≤ (1 / value k) * ((5:ℝ)^5*k) := hv'
        _ = _ := by ring

end A374603Embed

end

section

namespace A374603Embed
open Finset

theorem reciprocal_sum_le_prefix (U : Finset ℕ) (r : ℕ → ℝ) (idx : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j, 0 < r j) (hpos : ∀ k ∈ U, 0 < k) (hc : ∀ k ∈ U, Nat.Coprime k 6)
    (he : ∀ k ∈ U, r (idx k) = value k) (hN : ∀ k ∈ U, idx k < N) :
    (∑ k ∈ U, 1 / value k) ≤ 2 * ∑ j ∈ range N, 1 / r j := by
  have hclass (V : Finset ℕ) (hVU : V ⊆ U)
      (hpar : ∀ a ∈ V, ∀ b ∈ V, omegaCount a % 2 = omegaCount b % 2) :
      (∑ k ∈ V, 1 / value k) ≤ ∑ j ∈ range N, 1 / r j := by
    have hinj : Set.InjOn idx (↑V : Set ℕ) := by
      intro a ha b hb hab
      have haV : a ∈ V := ha
      have hbV : b ∈ V := hb
      have haU := hVU haV
      have hbU := hVU hbV
      apply frac_injective_on_parity (hpos a haU) (hpos b hbU) (hc a haU) (hc b hbU)
        (hpar a haV b hbV)
      have hv : value a = value b := by rw [← he a haU, ← he b hbU, hab]
      exact_mod_cast ((frac_cast a (hpos a haU) (hc a haU)).trans
        (hv.trans (frac_cast b (hpos b hbU) (hc b hbU)).symm))
    calc
      _ = ∑ k ∈ V, 1 / r (idx k) := sum_congr rfl (fun k hk => by rw [he k (hVU hk)])
      _ = ∑ j ∈ V.image idx, 1 / r j := (sum_image (f := fun j => 1 / r j) hinj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
          exact mem_range.mpr (hN k (hVU hk)))
        (fun j _ _ => div_nonneg (by norm_num) (hr j).le)
  let p (k : ℕ) : Prop := omegaCount k % 2 = 0
  rw [← sum_filter_add_sum_filter_not U p, two_mul]
  exact add_le_add
    (hclass (U.filter p) (filter_subset _ _) (fun a ha b hb =>
      ((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm))
    (hclass (U.filter (fun k => ¬p k)) (filter_subset _ _) (by
      intro a ha b hb
      have ha' : omegaCount a % 2 ≠ 0 := (mem_filter.mp ha).2
      have hb' : omegaCount b % 2 ≠ 0 := (mem_filter.mp hb).2
      omega))

theorem harmonicSet_properties {m k : ℕ} (hk : k ∈ harmonicSet m) :
    0 < k ∧ Nat.Coprime k 6 ∧ k ≤ 6 * 2^m + 1 := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
  have hj' := mem_range.mp hj
  exact ⟨by omega, (Nat.coprime_mul_left_add_left 1 6 j).mpr (Nat.coprime_one_left 6),
    by omega⟩

theorem harmonic_products_properties {m k : ℕ} (hk : k ∈ products (harmonicSet m)) :
    0 < k ∧ Nat.Coprime k 6 ∧ k ≤ (6 * 2^m + 1)^3 := by
  obtain ⟨⟨a,b,c⟩, ht, rfl⟩ := mem_image.mp hk
  have ha := harmonicSet_properties (mem_product.mp ht).1
  have hb := harmonicSet_properties (mem_product.mp (mem_product.mp ht).2).1
  have hc := harmonicSet_properties (mem_product.mp (mem_product.mp ht).2).2
  refine ⟨Nat.mul_pos (Nat.mul_pos ha.1 hb.1) hc.1,
    (ha.2.1.mul_left hb.2.1).mul_left hc.2.1, ?_⟩
  rw [pow_succ, pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha.2.2 hb.2.2) hc.2.2

theorem prefix_reciprocal_lower (r : ℕ → ℝ) (hr : ∀ j, 0 < r j)
    (hembed : ∀ k, 0 < k → Nat.Coprime k 6 → ∃ j, r j = value k) (m : ℕ) :
    ∃ N : ℕ, 0 < N ∧ r (N - 1) ≤ (5 : ℝ)^5 * (6 * (2 : ℝ)^m + 1)^3 ∧
      ((m : ℝ) / 12)^3 ≤ (2 * (5 : ℝ)^5) * ∑ j ∈ range N, 1 / r j := by
  classical
  let U := products (harmonicSet m)
  have hU (k : ℕ) (hk : k ∈ U) := harmonic_products_properties hk
  have hidx (k : ℕ) : ∃ j, k ∈ U → r j = value k := by
    by_cases hk : k ∈ U
    · obtain ⟨j, hj⟩ := hembed k (hU k hk).1 (hU k hk).2.1
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose idx he using hidx
  have hone : 1 ∈ harmonicSet m := by
    exact mem_image.mpr ⟨0, mem_range.mpr (by positivity), by norm_num⟩
  have hprod : 1 ∈ U := by
    exact mem_image.mpr ⟨(1,1,1), mem_product.mpr ⟨hone, mem_product.mpr ⟨hone, hone⟩⟩, rfl⟩
  let J := U.image idx
  have hJ : J.Nonempty := ⟨idx 1, mem_image_of_mem _ hprod⟩
  let j := J.max' hJ
  obtain ⟨k, hk, hkj⟩ := mem_image.mp (J.max'_mem hJ)
  refine ⟨j+1, Nat.succ_pos j, ?_, ?_⟩
  · change idx k = j at hkj
    rw [Nat.add_sub_cancel, ← hkj, he k hk]
    have hk' : (k : ℝ) ≤ (6 * (2 : ℝ)^m + 1)^3 := by exact_mod_cast (hU k hk).2.2
    calc
      value k ≤ (5 : ℝ)^5 * k / 3 ^ omegaCount k := value_le k
      _ ≤ (5 : ℝ)^5 * k := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_left hk' (by positivity)
  · have hN (k : ℕ) (hk : k ∈ U) : idx k < j+1 :=
      Nat.lt_succ_of_le (J.le_max' _ (mem_image_of_mem _ hk))
    calc
      _ ≤ (∑ a ∈ harmonicSet m, (1:ℝ)/a)^3 :=
        pow_le_pow_left₀ (by positivity) (harmonic_image_lower m) 3
      _ ≤ (5:ℝ)^5 * ∑ k ∈ U, 1 / value k :=
        lower_weights _ (fun k hk => (harmonicSet_properties hk).1)
      _ ≤ (5:ℝ)^5 * (2 * ∑ i ∈ range (j+1), 1 / r i) :=
        mul_le_mul_of_nonneg_left
          (reciprocal_sum_le_prefix U r idx (j+1) hr (fun k hk => (hU k hk).1)
            (fun k hk => (hU k hk).2.1) he hN) (by positivity)
      _ = _ := by ring

end A374603Embed

end

section

namespace A374603Embed
open Filter

theorem not_eventual_reciprocal_bound (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hembed : ∀ k, 0 < k → Nat.Coprime k 6 → ∃ j, r j = value k) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (r n)⁻¹ ≤ C * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))) := by
  rintro ⟨C, hC, htail⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp htail
  obtain ⟨A, B, hA, hB, hindex⟩ := A374603Sum.log_index_le_of_inv r hr C hC htail
  let S : ℝ := ∑ i ∈ Finset.range K, (r i)⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (hr i).le)
  let L := Real.log 2 + A + B
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let D : ℝ := (2 * 5^5) * (S + C * L^2)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (12^3 * D))
  have hm1 : (1 : ℝ) ≤ m := (le_max_left _ _).trans hm.le
  have hmD : 12^3 * D < (m : ℝ) := (le_max_right _ _).trans_lt hm
  obtain ⟨N, hN, hheight, hlower⟩ := prefix_reciprocal_lower r hr hembed m
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel hN]
  have hlog_index := hindex (N-1) m hheight
  rw [hcast] at hlog_index
  have hlogN : Real.log ((N : ℝ) + 1) ≤ L * m := calc
    _ ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) (by positivity)
    _ ≤ Real.log 2 + A + B * m := by linarith only [hlog_index]
    _ ≤ _ := by
      dsimp [L]
      have hnonneg : 0 ≤ Real.log 2 + A := by positivity
      have hmul := mul_le_mul_of_nonneg_left hm1 hnonneg
      nlinarith only [hmul]
  have hlog_sq : Real.log ((N : ℝ) + 1)^2 ≤ L^2 * (m : ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1)) hlogN 2
  have hupper := A374603Sum.sum_inv_of_eventual r (fun i => (hr i).le) K C hC.le hK N
  have hquad : ((m : ℝ) / 12)^3 ≤ D * (m : ℝ)^2 := calc
    _ ≤ (2 * (5 : ℝ)^5) * ∑ j ∈ Finset.range N, 1 / r j := hlower
    _ ≤ (2 * (5 : ℝ)^5) * (S + C * Real.log ((N : ℝ) + 1)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [S, one_div] using hupper
    _ ≤ (2 * (5 : ℝ)^5) * (S + C * (L^2 * (m : ℝ)^2)) := by
      gcongr
    _ ≤ D * (m : ℝ)^2 := by
      have hsq : (1 : ℝ) ≤ (m : ℝ)^2 := by nlinarith only [hm1, sq_nonneg ((m : ℝ) - 1)]
      have hSm := mul_le_mul_of_nonneg_left hsq hS
      unfold D
      calc
        _ ≤ (2 * (5 : ℝ)^5) * (S * (m : ℝ)^2 + C * (L^2 * (m : ℝ)^2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa only [mul_one] using add_le_add_left hSm (C * (L^2 * (m : ℝ)^2))
        _ = _ := by ring
  have hmpos : 0 < (m : ℝ) := by linarith only [hm1]
  have hstrict := mul_lt_mul_of_pos_right hmD (show 0 < (m : ℝ)^2 by positivity)
  linarith only [show (12 : ℝ)^3 * (D * (m : ℝ)^2) < (12 : ℝ)^3 * (((m : ℝ) / 12)^3) by
    calc
      _ = (12^3 * D) * (m : ℝ)^2 := by ring
      _ < (m : ℝ) * (m : ℝ)^2 := hstrict
      _ = _ := by ring, mul_le_mul_of_nonneg_left hquad (show (0 : ℝ) ≤ 12^3 by positivity)]

end A374603Embed

end

namespace A374603Solution

open OMA.S_oeis_a374603 Filter
open scoped Topology

private theorem admissible_embedded (k : ℕ) (hk : 0 < k) (hc : k.Coprime 6) :
    admissible (A374603Embed.frac k hk hc) := by
  obtain ⟨hn, hcp, hm, hmn, he, hd⟩ := A374603Embed.i2_conditions k hk hc
  refine ⟨2, A374603Embed.numerator k, A374603Embed.exponent k, by decide,
    hn, hm, hmn, he, hd, ?_, ?_⟩
  · intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [Nat.nth_prime_zero_eq_two]
      exact hcp.coprime_dvd_right (by decide)
    · rw [Nat.nth_prime_one_eq_three]
      exact hcp.coprime_dvd_right (by decide)
  · have hf := (Rat.num_div_den (A374603Embed.frac k hk hc)).symm
    change A374603Embed.frac k hk hc =
      ((A374603Embed.numerator k : ℤ) : ℚ) / ((3 ^ A374603Embed.exponent k : ℕ) : ℚ) at hf
    push_cast at hf ⊢
    simpa only [show (2:ℚ)+1=3 by norm_num] using hf

theorem result : ¬ (type_of% @OMA.S_oeis_a374603.main) := by
  rintro ⟨r,t,hr,ht,hlim,_⟩
  let R : ℕ → ℝ := fun n => (r n : ℝ)
  have rpos (n : ℕ) : 0 < R n := by
    have hadm := (hr.2 (r n)).2 ⟨n,rfl⟩
    obtain ⟨i,k,m,hi,hk,_,_,_,_,_,eq⟩ := hadm
    change (0:ℝ) < (r n : ℝ)
    exact_mod_cast (show 0 < r n from eq ▸ (by positivity))
  have hembed (k : ℕ) (hk : 0 < k) (hc : k.Coprime 6) : ∃ n, R n = A374603Embed.value k := by
    obtain ⟨n, hn⟩ := (hr.2 _).1 (admissible_embedded k hk hc)
    exact ⟨n, (congrArg (fun q : ℚ => (q : ℝ)) hn).trans (A374603Embed.frac_cast k hk hc)⟩
  have hrank (n : ℕ) : n+1 ≤ A374603Zeros.count (t n) := (ht n).1
  have hpos (n : ℕ) := A374603Zeros.pos_of_count_pos ((Nat.succ_pos n).trans_le (hrank n))
  obtain ⟨K,hK,hcount⟩ := A374603Zeros.eventual_count_bound t hrank
  let p : ℕ → ℝ := fun n => Real.pi * R n + Real.sqrt ((n:ℝ)+1)
  have hrounded : Tendsto (fun n => p n / (round (t n) : ℝ)) atTop (𝓝 1) := hlim
  have hcomp := A374603Zeros.eventual_comparison_rounded t p (hcount.mono fun _ h => h.1) hrounded
  apply A374603Embed.not_eventual_reciprocal_bound R rpos hembed
  exact A374603Sum.eventual_inv_of_height R t K hK rpos hpos (hcount.mono fun _ h => h.2) hcomp

end A374603Solution

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a374603.main) := A374603Solution.result
