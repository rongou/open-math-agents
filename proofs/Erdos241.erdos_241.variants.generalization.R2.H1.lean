import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R2

-- Proof of Erdos241.erdos_241.variants.generalization.R2.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos241.erdos_241.variants.generalization.R2.H1`

Proves:
1. Monotonicity `N ≤ M → Erdos241.f N r ≤ Erdos241.f M r` via `Finset.sup_mono`.
2. Exact `Real.rpow`-free `r`-th power characterization of `Erdos241.BoseChowlaConjecture r` for `r ≥ 2`:
   `(f N r : ℝ) ~[atTop] N ^ (1 / r) ↔ ∀ ε ∈ (0, 1), ∀ᶠ N, (1 - ε)^r * N ≤ (f N r)^r ≤ (1 + ε)^r * N`.
-/

namespace OMA.P_Erdos241_erdos_241_variants_generalization_R2_H1

open Filter Finset Real
open scoped Asymptotics

lemma f_mono (r N M : ℕ) (hNM : N ≤ M) : Erdos241.f N r ≤ Erdos241.f M r := by
  unfold Erdos241.f
  refine Finset.sup_mono ?_
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  exact ⟨hA.1.trans (Finset.Icc_subset_Icc_right hNM), hA.2⟩

lemma rpow_inv_pow (N r : ℕ) (hr : 1 ≤ r) :
    ((N : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ r = (N : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rw [one_div_mul_cancel hr0, Real.rpow_one]

lemma pow_le_iff_nonneg {a b : ℝ} {r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    a ≤ b ↔ a ^ r ≤ b ^ r := by
  constructor
  · intro h; exact pow_le_pow_left₀ ha h r
  · intro h
    by_contra hlt
    push Not at hlt
    have hstrict : b ^ r < a ^ r := pow_lt_pow_left₀ hlt hb (by omega)
    linarith

lemma boseChowla_iff_pow (r : ℕ) (hr : 2 ≤ r) :
    Erdos241.BoseChowlaConjecture r ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ N : ℕ in atTop,
        (1 - ε) ^ r * (N : ℝ) ≤ (Erdos241.f N r : ℝ) ^ r ∧
        (Erdos241.f N r : ℝ) ^ r ≤ (1 + ε) ^ r * (N : ℝ) := by
  unfold Erdos241.BoseChowlaConjecture
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  constructor
  · intro heq ε hε0 hε1
    filter_upwards [heq hε0] with N hN
    have hpow_nonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by positivity
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hpow_nonneg, abs_le] at hN
    have hlo : (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (Erdos241.f N r : ℝ) := by linarith [hN.1]
    have hhi : (Erdos241.f N r : ℝ) ≤ (1 + ε) * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by linarith [hN.2]
    have hlo_p := (pow_le_iff_nonneg (mul_nonneg (by linarith) hpow_nonneg)
      (Nat.cast_nonneg _) (by omega : 1 ≤ r)).mp hlo
    have hhi_p := (pow_le_iff_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by linarith) hpow_nonneg) (by omega : 1 ≤ r)).mp hhi
    rw [mul_pow, rpow_inv_pow N r (by omega)] at hlo_p hhi_p
    exact ⟨hlo_p, hhi_p⟩
  · intro hpow c hc
    let ε : ℝ := min c (1 / 2)
    have hε0 : 0 < ε := lt_min hc (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεc : ε ≤ c := min_le_left _ _
    filter_upwards [hpow ε hε0 hε1] with N ⟨hlo_p, hhi_p⟩
    have hpow_nonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by positivity
    rw [← rpow_inv_pow N r (by omega), ← mul_pow] at hlo_p hhi_p
    have hlo := (pow_le_iff_nonneg (mul_nonneg (by linarith) hpow_nonneg)
      (Nat.cast_nonneg _) (by omega : 1 ≤ r)).mpr hlo_p
    have hhi := (pow_le_iff_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (by linarith) hpow_nonneg) (by omega : 1 ≤ r)).mpr hhi_p
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hpow_nonneg, abs_le]
    constructor
    · nlinarith
    · nlinarith

end OMA.P_Erdos241_erdos_241_variants_generalization_R2_H1

theorem OMA.solution : OMA.R_Erdos241_erdos_241_variants_generalization_R2.H1 :=
  ⟨OMA.P_Erdos241_erdos_241_variants_generalization_R2_H1.f_mono,
   OMA.P_Erdos241_erdos_241_variants_generalization_R2_H1.boseChowla_iff_pow⟩
