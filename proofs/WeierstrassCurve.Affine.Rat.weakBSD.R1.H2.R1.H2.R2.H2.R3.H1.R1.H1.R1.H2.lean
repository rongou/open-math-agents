import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R1
import Mathlib

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H2.R1.H2: if `G` is analytic at `1`
with order `a` there and `G (2 - z) = (-1) ^ r * G z` near `1`, then `r` and `a` have the same
parity. Write `G z = (z - 1) ^ a * h z` with `h 1 ≠ 0`; the functional equation gives
`(-1) ^ a * h (2 - z) = (-1) ^ r * h z` away from `1`, hence at `1` by continuity.
-/

open Filter
open scoped Topology

namespace OMA.ParityOfOrder

lemma neg_one_pow_eq_iff {a r : ℕ} (h : (-1 : ℂ) ^ a = (-1 : ℂ) ^ r) : r % 2 = a % 2 := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := r)] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rw [ha, hr] at h <;> norm_num at h <;> omega

end OMA.ParityOfOrder

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R1_H1_R1.H2 := by
  intro G r a hG hord hfe
  rw [hG.meromorphicOrderAt_eq] at hord
  have ha : analyticOrderAt G 1 = (a : ℕ∞) := by
    cases h : analyticOrderAt G 1 with
    | top => simp [h] at hord
    | coe n =>
      rw [h] at hord
      simp only [ENat.map_natCast] at hord
      exact_mod_cast hord
  obtain ⟨h, hh, hh1, hGh⟩ := hG.analyticOrderAt_eq_natCast.mp ha
  have hrefl : Tendsto (fun z : ℂ => 2 - z) (𝓝 1) (𝓝 1) := by
    have : Continuous (fun z : ℂ => 2 - z) := by fun_prop
    simpa [show (2 : ℂ) - 1 = 1 by norm_num] using this.tendsto 1
  have hGh' : ∀ᶠ z in 𝓝 (1 : ℂ), G (2 - z) = (2 - z - 1) ^ a • h (2 - z) := hrefl.eventually hGh
  have hF : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ a * h (2 - z) - (-1 : ℂ) ^ r * h z = 0 := by
    have hev := (hfe.and (hGh.and hGh')).filter_mono (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
    filter_upwards [hev, self_mem_nhdsWithin] with z ⟨h1, h2, h3⟩ hz
    have hz' : (z - 1) ^ a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    rw [h2, h3, smul_eq_mul, smul_eq_mul, show (2 - z - 1 : ℂ) = (-1) * (z - 1) by ring,
      mul_pow] at h1
    apply mul_left_cancel₀ hz'
    linear_combination h1
  have hcont : ContinuousAt (fun z : ℂ => (-1 : ℂ) ^ a * h (2 - z) - (-1 : ℂ) ^ r * h z) 1 := by
    have h2 : ContinuousAt (fun z : ℂ => h (2 - z)) 1 := by
      have : ContinuousAt h ((fun z : ℂ => 2 - z) 1) := by
        simpa [show (2 : ℂ) - 1 = 1 by norm_num] using hh.continuousAt
      exact ContinuousAt.comp (g := h) this (by fun_prop)
    exact (continuousAt_const.mul h2).sub (continuousAt_const.mul hh.continuousAt)
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  have h0 : (-1 : ℂ) ^ a * h (2 - 1) - (-1 : ℂ) ^ r * h 1 = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hF.mono fun z hz => hz.symm))
  rw [show (2 : ℂ) - 1 = 1 by norm_num, ← sub_mul] at h0
  exact OMA.ParityOfOrder.neg_one_pow_eq_iff (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hh1))
