import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1
import Mathlib

/-!
# Dyadic lower comparison from eventual quotient doubling and higher-rank order bound

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H3`
(`∃ᶠ n in atTop, (3/4) * D(n) * ‖L(z_n)‖ ≤ D(n+1) * ‖L(z_{n+1})‖` for analytic order ≥ 2) to:
- `H1`: Eventual dyadic quotient growth `2 ^ (Module.finrank ℤ E.Point) * D(n) ≤ D(n+1)`.
- `H2`: Higher-rank analytic-order upper bound `meromorphicOrderAt L 1 ≤ Module.finrank ℤ E.Point`
  whenever `2 ≤ meromorphicOrderAt L 1` and `meromorphicOrderAt L 1 ≠ ⊤`.

In `main`, if `meromorphicOrderAt L 1 = ⊤` then `L(z_n) = 0` eventually. Otherwise
`meromorphicOrderAt L 1 = a ≤ r`, so `‖L(z_{n+1})‖ / ‖L(z_n)‖ → 2^(-a)` yields
`(3/4) * 2^(-a) * ‖L(z_n)‖ ≤ ‖L(z_{n+1})‖` eventually; combining with `2^r * D(n) ≤ D(n+1)`
and `1 ≤ 2^(r - a)` gives the desired lower comparison eventually (hence frequently).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H3_R1

open Filter
open scoped Topology

/-- Eventual dyadic quotient growth `2 ^ (Module.finrank ℤ E.Point) * D(n) ≤ D(n+1)`
over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let D (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    ∀ᶠ n in atTop, 2 ^ Module.finrank ℤ E.Point * D n ≤ D (n + 1)

/-- Higher-rank analytic-order upper bound `meromorphicOrderAt L 1 ≤ Module.finrank ℤ E.Point`
for curves with finite analytic order at least `2` over every number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    meromorphicOrderAt L 1 ≠ ⊤ →
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H3 := by
  intro h1 h2 K _ _ _ E hE L hL hge2
  dsimp only [OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H3]
  set D : ℕ → ℕ := fun n ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  set z : ℕ → ℂ := fun n ↦ 1 + (2 : ℂ)⁻¹ ^ n
  have hz_ne : ∀ n : ℕ, z n ≠ 1 := by
    intro n
    dsimp only [z]
    have hpow : ((2 : ℂ)⁻¹ ^ n) ≠ 0 := pow_ne_zero n (inv_ne_zero (by norm_num))
    intro heq
    exact hpow (by linear_combination heq)
  have hz_tendsto : Tendsto z atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hz_ne⟩
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℂ)⁻¹ ^ n) atTop (𝓝 (0 : ℂ)) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    simpa [z] using tendsto_const_nhds.add hpow
  cases hord : meromorphicOrderAt L 1 with
  | top =>
    have hL0 : ∀ᶠ w in 𝓝[≠] (1 : ℂ), L w = 0 := meromorphicOrderAt_eq_top_iff.mp hord
    have hz0 : ∀ᶠ n in atTop, L (z n) = 0 := hz_tendsto.eventually hL0
    have hz1 : ∀ᶠ n in atTop, L (z (n + 1)) = 0 :=
      (tendsto_add_atTop_nat 1).eventually hz0
    refine (hz0.and hz1).mono (fun n ⟨hn0, hn1⟩ ↦ ?_) |>.frequently
    change (3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖
    simp [hn0, hn1]
  | coe a =>
    have har : a ≤ (Module.finrank ℤ E.Point : ℤ) := by
      have hle := h2 K E L hL hge2 (by rw [hord]; exact WithTop.coe_ne_top)
      rw [hord] at hle
      exact WithTop.coe_le_coe.mp hle
    have hmer : MeromorphicAt L 1 := hL.1 1
    obtain ⟨g, hg_an, hg_ne, hLg⟩ := (meromorphicOrderAt_eq_int_iff hmer).mp hord
    have hLg_n : ∀ᶠ n in atTop, L (z n) = (z n - 1) ^ a • g (z n) :=
      hz_tendsto.eventually hLg
    have hLg_n1 : ∀ᶠ n in atTop, L (z (n + 1)) = (z (n + 1) - 1) ^ a • g (z (n + 1)) :=
      (tendsto_add_atTop_nat 1).eventually hLg_n
    have hg_tend : Tendsto (fun n ↦ ‖g (z n)‖) atTop (𝓝 ‖g 1‖) :=
      (hg_an.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hz_tendsto)).norm
    have hg_tend1 : Tendsto (fun n ↦ ‖g (z (n + 1))‖) atTop (𝓝 ‖g 1‖) :=
      hg_tend.comp (tendsto_add_atTop_nat 1)
    have hgnorm_pos : 0 < ‖g 1‖ := norm_pos_iff.mpr hg_ne
    have hg_ratio : ∀ᶠ n in atTop, (3 / 4 : ℝ) * ‖g (z n)‖ ≤ ‖g (z (n + 1))‖ := by
      have hsub : Tendsto (fun n ↦ ‖g (z (n + 1))‖ - (3 / 4 : ℝ) * ‖g (z n)‖) atTop
          (𝓝 (‖g 1‖ - (3 / 4 : ℝ) * ‖g 1‖)) :=
        hg_tend1.sub (tendsto_const_nhds.mul hg_tend)
      have hpos : 0 < ‖g 1‖ - (3 / 4 : ℝ) * ‖g 1‖ := by linarith
      exact (hsub.eventually (Ioi_mem_nhds hpos)).mono fun n hn ↦ by linarith
    have hD_ev : ∀ᶠ n in atTop, 2 ^ Module.finrank ℤ E.Point * D n ≤ D (n + 1) := h1 K E
    refine ((hD_ev.and (hLg_n.and (hLg_n1.and hg_ratio))).mono fun n ⟨hDn, hn0, hn1, hgn⟩ ↦ ?_).frequently
    have hzn_sub : z n - 1 = (2 : ℂ)⁻¹ ^ n := by dsimp only [z]; ring
    have hzn1_sub : z (n + 1) - 1 = (2 : ℂ)⁻¹ * (z n - 1) := by
      dsimp only [z]
      rw [pow_succ']
      ring
    have hnorm0 : ‖L (z n)‖ = ‖(z n - 1) ^ a‖ * ‖g (z n)‖ := by
      rw [hn0, smul_eq_mul, norm_mul]
    have hnorm1 : ‖L (z (n + 1))‖ = (2 : ℝ) ^ (-a) * ‖(z n - 1) ^ a‖ * ‖g (z (n + 1))‖ := by
      rw [hn1, smul_eq_mul, norm_mul, hzn1_sub, mul_zpow, norm_mul, norm_zpow, norm_inv,
        Complex.norm_ofNat, inv_zpow, zpow_neg]
    have hpow_ge : (1 : ℝ) ≤ ((2 ^ Module.finrank ℤ E.Point : ℕ) : ℝ) * (2 : ℝ) ^ (-a) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hDn_real : ((2 ^ Module.finrank ℤ E.Point : ℕ) : ℝ) * (D n : ℝ) ≤ (D (n + 1) : ℝ) := by
      exact_mod_cast hDn
    have hLstep : (3 / 4 : ℝ) * (2 : ℝ) ^ (-a) * ‖L (z n)‖ ≤ ‖L (z (n + 1))‖ := by
      rw [hnorm0, hnorm1]
      have hnonneg : 0 ≤ (2 : ℝ) ^ (-a) * ‖(z n - 1) ^ a‖ := by positivity
      calc (3 / 4 : ℝ) * (2 : ℝ) ^ (-a) * (‖(z n - 1) ^ a‖ * ‖g (z n)‖)
          = ((2 : ℝ) ^ (-a) * ‖(z n - 1) ^ a‖) * ((3 / 4 : ℝ) * ‖g (z n)‖) := by ring
        _ ≤ ((2 : ℝ) ^ (-a) * ‖(z n - 1) ^ a‖) * ‖g (z (n + 1))‖ :=
            mul_le_mul_of_nonneg_left hgn hnonneg
        _ = (2 : ℝ) ^ (-a) * ‖(z n - 1) ^ a‖ * ‖g (z (n + 1))‖ := by ring
    calc (3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖
        = 1 * ((3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖) := (one_mul _).symm
      _ ≤ (((2 ^ Module.finrank ℤ E.Point : ℕ) : ℝ) * (2 : ℝ) ^ (-a)) *
            ((3 / 4 : ℝ) * (D n : ℝ) * ‖L (z n)‖) :=
          mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      _ = (((2 ^ Module.finrank ℤ E.Point : ℕ) : ℝ) * (D n : ℝ)) *
            ((3 / 4 : ℝ) * (2 : ℝ) ^ (-a) * ‖L (z n)‖) := by ring
      _ ≤ (D (n + 1) : ℝ) * ‖L (z (n + 1))‖ :=
          mul_le_mul hDn_real hLstep (by positivity) (Nat.cast_nonneg _)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H3_R1
