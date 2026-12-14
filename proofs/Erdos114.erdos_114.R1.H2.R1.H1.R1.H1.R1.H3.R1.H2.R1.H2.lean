import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2`:
power-map `X ^ n` bounded-interval Crofton bound `≤ 12 * τ ^ 2` (`6 ≤ n`, `0 < τ ≤ 1/1000`).

We decompose the preimage `(X ^ n) ⁻¹' (S \ {0})` for `S = Ib` and `S = Mb '' Ib` into `2 * n`
smooth disjoint radial arms indexed by `j : Bool × Fin n`. On each arm, the normal projection
`f_{j, θ}(r) = Im(arm_j(r) * exp(-I * θ))` has strictly monotone tangent angle swinging by
at most `2 * arctan(3 τ) < π / 2 < π`, hence at most one interior critical point in `(0, 3)`.
Integrating the `h`-fibre count yields `∫ r in Ioo 0 3, |f'_{j, θ}(r)|`, and Tonelli's theorem
with `∫ θ in Ioo 0 π, |sin(α - θ)| = 2` evaluates the difference of Crofton functionals as
`2 * ∫ r in Ioo 0 3, r ^ (1/n - 1) * (1 - (1 + τ² r²)^(-(1 + 1/n)/2))`
`≤ (1 + 1/n) * τ² * 3^(2 + 1/n) / (2 + 1/n) ≤ 12 * τ²`.
-/

namespace CurvH2H2Helpers

open Polynomial Complex MeasureTheory Set Filter Real
open scoped BigOperators

section ElementaryIntegrals

lemma integral_abs_sin_sub_Ioo (α : ℝ) :
    ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| = 2 := by
  have hioo : ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.sin (α - θ)| =
      ∫ θ in (0 : ℝ)..Real.pi, |Real.sin (α - θ)| := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hioo, intervalIntegral.integral_comp_sub_left (fun u => |Real.sin u|) α, sub_zero]
  set k : ℤ := Int.floor (α / Real.pi)
  let β : ℝ := α - (k : ℝ) * Real.pi
  have hk_le : (k : ℝ) ≤ α / Real.pi := Int.floor_le _
  have hk_lt : α / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hβ0 : 0 ≤ β := by
    dsimp [β]
    have hmul := (le_div_iff₀ Real.pi_pos).mp hk_le
    linarith
  have hβ_pi : β < Real.pi := by
    dsimp [β]
    have hmul := (div_lt_iff₀ Real.pi_pos).mp hk_lt
    linarith
  have hper : ∀ u : ℝ, |Real.sin (u + (k : ℝ) * Real.pi)| = |Real.sin u| := by
    intro u
    rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hshift : ∫ u in (α - Real.pi)..α, |Real.sin u| = ∫ v in (β - Real.pi)..β, |Real.sin v| := by
    have heq := intervalIntegral.integral_comp_add_right (fun u : ℝ => |Real.sin u|) ((k : ℝ) * Real.pi)
      (a := β - Real.pi) (b := β)
    have ha : β - Real.pi + (k : ℝ) * Real.pi = α - Real.pi := by dsimp [β]; ring
    have hb : β + (k : ℝ) * Real.pi = α := by dsimp [β]; ring
    rw [ha, hb] at heq
    calc ∫ u in (α - Real.pi)..α, |Real.sin u|
        = ∫ x in (β - Real.pi)..β, |Real.sin (x + (k : ℝ) * Real.pi)| := heq.symm
      _ = ∫ v in (β - Real.pi)..β, |Real.sin v| := by
          refine intervalIntegral.integral_congr fun v _ => hper v
  rw [hshift]
  have hint_sin : Continuous (fun v : ℝ => |Real.sin v|) := Real.continuous_sin.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_sin.intervalIntegrable (β - Real.pi) 0) (hint_sin.intervalIntegrable 0 β)]
  have h1 : ∫ v in (β - Real.pi)..0, |Real.sin v| = 1 + Real.cos β := by
    have hcon : EqOn (fun v => |Real.sin v|) (fun v => -Real.sin v) (uIcc (β - Real.pi) 0) := by
      intro v hv
      rw [uIcc_of_le (by linarith : β - Real.pi ≤ 0)] at hv
      have hv_nonpos : Real.sin v ≤ 0 := by
        rw [← neg_neg (Real.sin v), neg_nonpos, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.2]) (by linarith [hv.1])
      exact abs_of_nonpos hv_nonpos
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_neg, integral_sin,
      Real.cos_zero, Real.cos_sub_pi]
    ring
  have h2 : ∫ v in (0 : ℝ)..β, |Real.sin v| = 1 - Real.cos β := by
    have hcon : EqOn (fun v => |Real.sin v|) Real.sin (uIcc 0 β) := by
      intro v hv
      rw [uIcc_of_le hβ0] at hv
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (by linarith [hv.2]))
    rw [intervalIntegral.integral_congr hcon, integral_sin, Real.cos_zero]
  rw [h1, h2]
  ring

lemma integral_ncard_strictMono {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hint : IntervalIntegrable f' volume a b) (hmono : StrictMonoOn f (Icc a b))
    (hnn : ∀ r ∈ Ioo a b, 0 ≤ f' r) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| := by
  have hae : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =ᵐ[volume]
      (Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ)) := by
    have hsub : {h : ℝ | (({r ∈ Ioo a b | f r = h}).ncard : ℝ) ≠
        (Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ)) h} ⊆ {f a, f b} := by
      intro h hne
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      by_cases hmem : h ∈ Ioo (f a) (f b)
      · have hiv : Ioo (f a) (f b) ⊆ f '' Ioo a b := by
          intro y hy
          have hsub_iv := intermediate_value_Icc hab hcont
          obtain ⟨r, hr, rfl⟩ := hsub_iv ⟨hy.1.le, hy.2.le⟩
          have hr_oo : r ∈ Ioo a b := by
            rcases eq_or_lt_of_le hr.1 with rfl | h1
            · exfalso; linarith [hy.1]
            rcases eq_or_lt_of_le hr.2 with rfl | h2
            · exfalso; linarith [hy.2]
            exact ⟨h1, h2⟩
          exact ⟨r, hr_oo, rfl⟩
        obtain ⟨r, hr, rfl⟩ := hiv hmem
        have hsing : {x ∈ Ioo a b | f x = f r} = {r} := by
          ext x
          simp only [mem_setOf_eq, mem_singleton_iff]
          constructor
          · intro ⟨hx, heq⟩; exact hmono.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hr) heq
          · rintro rfl; exact ⟨hr, rfl⟩
        simp only [mem_setOf_eq, hsing, Set.ncard_singleton, Nat.cast_one,
          indicator_of_mem hmem] at hne
        exact hne rfl
      · have hempty : {x ∈ Ioo a b | f x = h} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hx heq
          have h1 : f a < f x := hmono (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self hx) hx.1
          have h2 : f x < f b := hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab) hx.2
          rw [heq] at h1 h2
          exact hmem ⟨h1, h2⟩
        simp only [mem_setOf_eq, hempty, Set.ncard_empty, Nat.cast_zero,
          indicator_of_notMem hmem] at hne
        exact hne rfl
    have h0 : volume ({f a, f b} : Set ℝ) = 0 :=
      (Set.finite_insert.mpr (Set.finite_singleton (f b))).measure_zero _
    exact eventuallyEq_iff_exists_mem.mpr
      ⟨({f a, f b} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simpa using h0), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
  have hind_int : Integrable ((Ioo (f a) (f b)).indicator (fun _ => (1 : ℝ))) :=
    (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (s := Ioo (f a) (f b))
      (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  refine ⟨hind_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
    mul_one]
  have hle_fab : f a ≤ f b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hlt).le
  rw [Real.volume_real_Ioo_of_le hle_fab, ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hcont hf' hint, intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  exact (abs_of_nonneg (hnn r hr)).symm

lemma integral_ncard_strictAnti {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hf' : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r)
    (hint : IntervalIntegrable f' volume a b) (hanti : StrictAntiOn f (Icc a b))
    (hnp : ∀ r ∈ Ioo a b, f' r ≤ 0) :
    Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| := by
  have hneg := integral_ncard_strictMono hab hcont.neg (fun r hr => (hf' r hr).neg) hint.neg
    (fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)) (fun r hr => neg_nonneg.mpr (hnp r hr))
  have hncard_eq : (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) =
      fun h : ℝ => (({r ∈ Ioo a b | (-f) r = -h}).ncard : ℝ) := by
    funext h; congr 1; congr 1; ext r; simp [neg_inj]
  rw [hncard_eq]
  have hint_neg : Integrable (fun h : ℝ => (({r ∈ Ioo a b | (-f) r = -h}).ncard : ℝ)) :=
    hneg.1.comp_neg
  refine ⟨hint_neg, ?_⟩
  rw [integral_neg_eq_self (fun h : ℝ => (({r ∈ Ioo a b | (-f) r = h}).ncard : ℝ)), hneg.2]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp [abs_neg]

end ElementaryIntegrals

section ArmsAndBijection

lemma integral_ncard_one_turning {f f' ψ : ℝ → ℝ} (g : ℝ → ℝ) (θ : ℝ)
    (hcont : ContinuousOn f (Icc 0 3)) (hψ_cont : ContinuousOn ψ (Icc 0 3))
    (hf' : ∀ r ∈ Ioo (0 : ℝ) 3, HasDerivAt f (f' r) r)
    (hf'_eq : ∀ r ∈ Ioo (0 : ℝ) 3, f' r = g r * Real.sin (ψ r - θ))
    (hg_pos : ∀ r ∈ Ioo (0 : ℝ) 3, 0 < g r)
    (hψ_mono : StrictMonoOn ψ (Icc 0 3) ∨ StrictAntiOn ψ (Icc 0 3))
    (hψ_range : |ψ 3 - ψ 0| ≤ Real.pi / 2)
    (hint : IntervalIntegrable f' volume 0 3) :
    Integrable (fun h : ℝ => (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ)) ∧
      ∫ h : ℝ, (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ) = ∫ r in Ioo (0 : ℝ) 3, |f' r| ∧
      ∫ h : ℝ, (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ) = ∫ r in Ioo (0 : ℝ) 3, |f' r| := by
  have hioc_ioo : (fun h : ℝ => (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ)) =ᵐ[volume]
      (fun h : ℝ => (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)) := by
    have hsub : {h : ℝ | (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ) ≠
        (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)} ⊆ {f 3} := by
      intro h hne
      by_contra hnot
      have heq : {r ∈ Ioc (0 : ℝ) 3 | f r = h} = {r ∈ Ioo (0 : ℝ) 3 | f r = h} := by
        ext r; simp only [mem_setOf_eq, mem_Ioc, mem_Ioo]; constructor
        · rintro ⟨⟨h1, h2⟩, hfr⟩
          refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hfr⟩
          rintro rfl; exact hnot (Set.mem_singleton_iff.mpr hfr.symm)
        · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, h2.le⟩, hfr⟩
      exact hne (by rw [heq])
    exact eventuallyEq_iff_exists_mem.mpr ⟨({f 3} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), fun h hh => by
      by_contra hne; exact hh (hsub hne)⟩
  -- Helper for any subinterval (a, b) ⊆ (0, 3) where sin(ψ r - θ) has no zero:
  have hpiece : ∀ {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb3 : b ≤ 3)
      (hnosin : ∀ r ∈ Ioo a b, Real.sin (ψ r - θ) ≠ 0),
      Integrable (fun h : ℝ => (({r ∈ Ioo a b | f r = h}).ncard : ℝ)) ∧
        ∫ h : ℝ, (({r ∈ Ioo a b | f r = h}).ncard : ℝ) = ∫ r in Ioo a b, |f' r| ∧
        ∀ h : ℝ, {r ∈ Ioo a b | f r = h}.Finite := by
    intro a b hab ha0 hb3 hnosin
    have hcont_ab : ContinuousOn f (Icc a b) := hcont.mono (Icc_subset_Icc ha0 hb3)
    have hf'_ab : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r := fun r hr =>
      hf' r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩
    have hint_ab : IntervalIntegrable f' volume a b := by
      refine hint.mono_set ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
      exact Set.uIcc_subset_Icc ⟨ha0, by linarith⟩ ⟨by linarith, hb3⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hempty : ∀ h : ℝ, {r ∈ Ioo a a | f r = h} = ∅ := fun h => by simp
      have hfun0 : (fun h : ℝ => (({r ∈ Ioo a a | f r = h}).ncard : ℝ)) = fun _ : ℝ => (0 : ℝ) := by
        funext h; simp [hempty h]
      rw [hfun0]
      exact ⟨(MeasureTheory.integrable_zero ℝ ℝ volume : Integrable (fun _ : ℝ => (0 : ℝ)) volume),
        by simp, fun h => by rw [hempty h]; exact Set.finite_empty⟩
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have huIoo : ∀ r ∈ Ioo a b, uIcc r ((a + b) / 2) ⊆ Ioo a b := fun r hr x hx => by
      rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hr.1, hmid.1], by linarith [hr.2, hmid.2]⟩
    have hsin_cont : ContinuousOn (fun r => Real.sin (ψ r - θ)) (Ioo a b) :=
      Real.continuous_sin.continuousOn.comp ((hψ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hb3))).sub
        continuousOn_const) (mapsTo_univ _ _)
    have hcsign : (∀ r ∈ Ioo a b, 0 < f' r) ∨ (∀ r ∈ Ioo a b, f' r < 0) := by
      rcases lt_or_gt_of_ne (hnosin ((a + b) / 2) hmid) with hneg | hpos
      · right
        intro r hr
        have hs : Real.sin (ψ r - θ) < 0 := by
          by_contra hge
          push Not at hge
          have hiv := intermediate_value_uIcc (hsin_cont.mono (huIoo r hr))
          have h0_mem : (0 : ℝ) ∈ uIcc (Real.sin (ψ r - θ)) (Real.sin (ψ ((a + b) / 2) - θ)) := by
            rw [uIcc_of_ge (hneg.le.trans hge)]; exact ⟨hneg.le, hge⟩
          obtain ⟨c, hc, hce⟩ := hiv h0_mem
          exact hnosin c ((huIoo r hr) hc) hce
        rw [hf'_eq r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩]
        exact mul_neg_of_pos_of_neg (hg_pos r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩) hs
      · left
        intro r hr
        have hs : 0 < Real.sin (ψ r - θ) := by
          by_contra hle
          push Not at hle
          have hiv := intermediate_value_uIcc (hsin_cont.mono (huIoo r hr))
          have h0_mem : (0 : ℝ) ∈ uIcc (Real.sin (ψ r - θ)) (Real.sin (ψ ((a + b) / 2) - θ)) := by
            rw [uIcc_of_le (hle.trans hpos.le)]; exact ⟨hle, hpos.le⟩
          obtain ⟨c, hc, hce⟩ := hiv h0_mem
          exact hnosin c ((huIoo r hr) hc) hce
        rw [hf'_eq r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩]
        exact mul_pos (hg_pos r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩) hs
    rcases hcsign with hpos | hneg
    · have hmono : StrictMonoOn f (Icc a b) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont_ab fun r hr => ?_
        rw [interior_Icc] at hr
        rw [(hf'_ab r hr).deriv]
        exact hpos r hr
      have hres := integral_ncard_strictMono hab hcont_ab hf'_ab hint_ab hmono fun r hr => (hpos r hr).le
      refine ⟨hres.1, hres.2, fun h => Set.Subsingleton.finite fun r1 hr1 r2 hr2 => ?_⟩
      exact hmono.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
    · have hanti : StrictAntiOn f (Icc a b) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont_ab fun r hr => ?_
        rw [interior_Icc] at hr
        rw [(hf'_ab r hr).deriv]
        exact hneg r hr
      have hres := integral_ncard_strictAnti hab hcont_ab hf'_ab hint_ab hanti fun r hr => (hneg r hr).le
      refine ⟨hres.1, hres.2, fun h => Set.Subsingleton.finite fun r1 hr1 r2 hr2 => ?_⟩
      exact hanti.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
  by_cases hzero : ∃ c ∈ Ioo (0 : ℝ) 3, Real.sin (ψ c - θ) = 0
  · obtain ⟨c, hc, hc_sin⟩ := hzero
    rw [Real.sin_eq_zero_iff] at hc_sin
    obtain ⟨k, hk⟩ := hc_sin
    have hdiff_lt : ∀ r ∈ Ioo (0 : ℝ) 3, r ≠ c → 0 < |ψ r - ψ c| ∧ |ψ r - ψ c| < Real.pi := by
      intro r hr hne
      have hne_ψ : ψ r ≠ ψ c := by
        rcases hψ_mono with hm | ha
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (hm (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hc) hlt).ne
          · exact (hm (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hr) hgt).ne'
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (ha (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hc) hlt).ne'
          · exact (ha (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hr) hgt).ne
      have hpos : 0 < |ψ r - ψ c| := abs_pos.mpr (sub_ne_zero.mpr hne_ψ)
      have hle_bd : |ψ r - ψ c| ≤ Real.pi / 2 := by
        rcases hψ_mono with hm | ha
        · have h0r := (hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hr) hr.1).le
          have hr3 := (hm (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr (by norm_num)) hr.2).le
          have h0c := (hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hc) hc.1).le
          have hc3 := (hm (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr (by norm_num)) hc.2).le
          rw [abs_le]
          constructor
          · linarith [le_abs_self (ψ 3 - ψ 0), hψ_range]
          · linarith [le_abs_self (ψ 3 - ψ 0), hψ_range]
        · have h0r := (ha (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hr) hr.1).le
          have hr3 := (ha (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr (by norm_num)) hr.2).le
          have h0c := (ha (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hc) hc.1).le
          have hc3 := (ha (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr (by norm_num)) hc.2).le
          rw [abs_le]
          constructor
          · linarith [neg_le_abs (ψ 3 - ψ 0), hψ_range]
          · linarith [neg_le_abs (ψ 3 - ψ 0), hψ_range]
      exact ⟨hpos, lt_of_le_of_lt hle_bd (by linarith [Real.pi_pos])⟩
    have hno_1 : ∀ r ∈ Ioo 0 c, Real.sin (ψ r - θ) ≠ 0 := by
      intro r hr h0
      have hr03 : r ∈ Ioo (0 : ℝ) 3 := ⟨hr.1, hr.2.trans hc.2⟩
      obtain ⟨hpos, hlt⟩ := hdiff_lt r hr03 hr.2.ne
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have hdiff_eq : ψ r - ψ c = ((m - k : ℤ) : ℝ) * Real.pi := by
        push_cast; linarith
      rw [hdiff_eq, abs_mul, abs_of_pos Real.pi_pos] at hpos hlt
      have hmk0 : (m - k : ℤ) = 0 :=
        Int.abs_lt_one_iff.mp (by exact_mod_cast (show |((m - k : ℤ) : ℝ)| < 1 by nlinarith [Real.pi_pos]))
      rw [hmk0, Int.cast_zero, abs_zero, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hno_2 : ∀ r ∈ Ioo c 3, Real.sin (ψ r - θ) ≠ 0 := by
      intro r hr h0
      have hr03 : r ∈ Ioo (0 : ℝ) 3 := ⟨hc.1.trans hr.1, hr.2⟩
      obtain ⟨hpos, hlt⟩ := hdiff_lt r hr03 hr.1.ne'
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have hdiff_eq : ψ r - ψ c = ((m - k : ℤ) : ℝ) * Real.pi := by
        push_cast; linarith
      rw [hdiff_eq, abs_mul, abs_of_pos Real.pi_pos] at hpos hlt
      have hmk0 : (m - k : ℤ) = 0 :=
        Int.abs_lt_one_iff.mp (by exact_mod_cast (show |((m - k : ℤ) : ℝ)| < 1 by nlinarith [Real.pi_pos]))
      rw [hmk0, Int.cast_zero, abs_zero, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨hi1, he1, hfin1⟩ := hpiece hc.1.le le_rfl hc.2.le hno_1
    obtain ⟨hi2, he2, hfin2⟩ := hpiece hc.2.le hc.1.le le_rfl hno_2
    have hadd_ae : (fun h : ℝ => (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)) =ᵐ[volume]
        (fun h : ℝ => (({r ∈ Ioo 0 c | f r = h}).ncard : ℝ) +
          (({r ∈ Ioo c 3 | f r = h}).ncard : ℝ)) := by
      have hsub : {h : ℝ | (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ) ≠
          (({r ∈ Ioo 0 c | f r = h}).ncard : ℝ) + (({r ∈ Ioo c 3 | f r = h}).ncard : ℝ)} ⊆ {f c} := by
        intro h hne
        by_contra hfc
        have hdisj : Disjoint {r ∈ Ioo 0 c | f r = h} {r ∈ Ioo c 3 | f r = h} :=
          Set.disjoint_left.mpr fun r hr1 hr2 => by linarith [hr1.1.2, hr2.1.1]
        have hunion : {r ∈ Ioo (0 : ℝ) 3 | f r = h} = {r ∈ Ioo 0 c | f r = h} ∪ {r ∈ Ioo c 3 | f r = h} := by
          ext r; simp only [mem_setOf_eq, mem_Ioo, mem_union]; constructor
          · rintro ⟨⟨h1, h2⟩, rfl⟩
            rcases lt_trichotomy r c with hr | rfl | hr
            · exact Or.inl ⟨⟨h1, hr⟩, rfl⟩
            · exact absurd rfl hfc
            · exact Or.inr ⟨⟨hr, h2⟩, rfl⟩
          · rintro (⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩) <;>
              exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, rfl⟩
        have hnc : ({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard =
            ({r ∈ Ioo 0 c | f r = h}).ncard + ({r ∈ Ioo c 3 | f r = h}).ncard := by
          rw [hunion, Set.ncard_union_eq hdisj (hfin1 h) (hfin2 h)]
        have hncR : (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ) =
            (({r ∈ Ioo 0 c | f r = h}).ncard : ℝ) + (({r ∈ Ioo c 3 | f r = h}).ncard : ℝ) := by
          exact_mod_cast hnc
        exact hne hncR
      exact eventuallyEq_iff_exists_mem.mpr ⟨({f c} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), fun h hh => by
        by_contra hne; exact hh (hsub hne)⟩
    have hi_ioo : Integrable (fun h : ℝ => (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)) :=
      (hi1.add hi2).congr hadd_ae.symm
    have he_ioo : ∫ h : ℝ, (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ) =
        ∫ r in Ioo (0 : ℝ) 3, |f' r| := by
      rw [integral_congr_ae hadd_ae, integral_add hi1 hi2, he1, he2]
      have habs : IntervalIntegrable (fun r => |f' r|) volume 0 3 := hint.abs
      have habs1 : IntervalIntegrable (fun r => |f' r|) volume 0 c := by
        refine habs.mono_set ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
        exact Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨hc.1.le, hc.2.le⟩
      have habs2 : IntervalIntegrable (fun r => |f' r|) volume c 3 := by
        refine habs.mono_set ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
        exact Set.uIcc_subset_Icc ⟨hc.1.le, hc.2.le⟩ ⟨by norm_num, le_rfl⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals habs1 habs2
      rw [intervalIntegral.integral_of_le hc.1.le, intervalIntegral.integral_of_le hc.2.le,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsplit
      exact hsplit
    exact ⟨hi_ioo.congr hioc_ioo.symm, he_ioo, (integral_congr_ae hioc_ioo).trans he_ioo⟩
  · push Not at hzero
    obtain ⟨hi, he, _⟩ := hpiece (by norm_num : (0 : ℝ) ≤ 3) le_rfl le_rfl hzero
    exact ⟨hi.congr hioc_ioo.symm, he, (integral_congr_ae hioc_ioo).trans he⟩

end ArmsAndBijection

section HelpersAndArms

private lemma ncard_iUnion_finset {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hdisj : Pairwise fun i j => Disjoint (f i) (f j)) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hdisj_i : Disjoint (f i) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdisj (ne_of_mem_of_not_mem hj hi).symm
    have hfin_i : (f i).Finite := hfin i (Finset.mem_insert_self i s)
    have hfin_s : (⋃ x ∈ s, f x).Finite :=
      Set.Finite.biUnion s.finite_toSet fun j hj => hfin j (Finset.mem_insert_of_mem hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi, Set.ncard_union_eq hdisj_i hfin_i hfin_s,
      ih (fun j hj => hfin j (Finset.mem_insert_of_mem hj))]

private lemma one_sub_one_add_rpow_neg_le {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) :
    1 - (1 + u) ^ (-p) ≤ p * u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  have hderiv_1pt : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt (fun r : ℝ => (1 + r) ^ (-p)) (-p * (1 + t) ^ (-p - 1)) t := fun t ht =>
    (((hasDerivAt_id t).const_add (1 : ℝ)).rpow_const (p := -p)
      (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))).congr_deriv (by dsimp; ring)
  have hmvt : ∃ c ∈ Ioo (0 : ℝ) u,
      -p * (1 + c) ^ (-p - 1) = ((1 + u) ^ (-p) - (1 + (0 : ℝ)) ^ (-p)) / (u - 0) :=
    exists_hasDerivAt_eq_slope (fun r : ℝ => (1 + r) ^ (-p))
      (fun r : ℝ => -p * (1 + r) ^ (-p - 1)) hu_pos
      (continuousOn_of_forall_continuousAt fun t ht => (hderiv_1pt t ht).continuousAt)
      (fun t ht => hderiv_1pt t (Ioo_subset_Icc_self ht))
  obtain ⟨c, hc, hslope⟩ := hmvt
  rw [add_zero, Real.one_rpow, sub_zero, eq_div_iff hu_pos.ne'] at hslope
  have h1 : 1 - (1 + u) ^ (-p) = (p * (1 + c) ^ (-p - 1)) * u := by linarith
  have hle1 : (1 + c) ^ (-p - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hc.1]) (by linarith)
  rw [h1]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hle1) hu_pos.le

private noncomputable def Ib_set : Set ℂ := {w | w.im = 0 ∧ |w.re| ≤ 3}
private noncomputable def Mb_gen (τ₀ : ℝ) (w : ℂ) : ℂ := w / (1 - Complex.I * (τ₀ : ℂ) * w)
private noncomputable def arm_σ (b : Bool) : ℝ := if b then -1 else 1
private noncomputable def arm_φ₀ (n : ℕ) (j : Bool × Fin n) : ℝ :=
  ((if j.1 then 1 else 0 : ℝ) + 2 * (j.2 : ℝ)) * Real.pi / (n : ℝ)
private noncomputable def arm_ρ (τ₀ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (r / Real.sqrt (1 + τ₀ ^ 2 * r ^ 2)) ^ (1 / (n : ℝ))
private noncomputable def arm_α (τ₀ : ℝ) (n : ℕ) (j : Bool × Fin n) (r : ℝ) : ℝ :=
  arm_φ₀ n j + arm_σ j.1 * Real.arctan (τ₀ * r) / (n : ℝ)
private noncomputable def arm_ψ (τ₀ : ℝ) (n : ℕ) (j : Bool × Fin n) (r : ℝ) : ℝ :=
  arm_φ₀ n j + arm_σ j.1 * (1 + 1 / (n : ℝ)) * Real.arctan (τ₀ * r)
private noncomputable def arm_g (τ₀ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2)
private noncomputable def arm (τ₀ : ℝ) (n : ℕ) (j : Bool × Fin n) (r : ℝ) : ℂ :=
  (arm_ρ τ₀ n r : ℂ) * Complex.exp ((arm_α τ₀ n j r : ℂ) * Complex.I)

private lemma arm_σ_sq (b : Bool) : arm_σ b ^ 2 = 1 := by cases b <;> norm_num [arm_σ]
private lemma arm_σ_abs (b : Bool) : |arm_σ b| = 1 := by cases b <;> norm_num [arm_σ]

private lemma arm_ρ_pos {τ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < arm_ρ τ₀ n r := by
  dsimp [arm_ρ]
  exact Real.rpow_pos_of_pos (div_pos hr (Real.sqrt_pos.mpr (by positivity))) _

private lemma arm_pow_eq {τ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (j : Bool × Fin n) :
    (arm τ₀ n j r) ^ n = Mb_gen τ₀ ((arm_σ j.1 * r : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq_pos : 0 < 1 + τ₀ ^ 2 * r ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hu_pos : 0 < r / Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) := div_pos hr hsqrt_pos
  have hρ_pow : (arm_ρ τ₀ n r : ℂ) ^ n = ((r / Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Complex.ofReal_inj]
    dsimp [arm_ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hexp_pow : (Complex.exp ((arm_α τ₀ n j r : ℂ) * Complex.I)) ^ n =
      (arm_σ j.1 : ℂ) * (((1 : ℂ) + (arm_σ j.1 : ℂ) * ((τ₀ * r : ℝ) : ℂ) * Complex.I) /
        ((Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((arm_α τ₀ n j r : ℂ) * Complex.I) =
        ((if j.1 then 1 else 0 : ℝ) * Real.pi : ℂ) * Complex.I +
        ((j.2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((arm_σ j.1 * Real.arctan (τ₀ * r) : ℝ) : ℂ) * Complex.I := by
      dsimp [arm_α, arm_φ₀]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hn_ne]
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      one_pow, mul_one]
    have hsign : Complex.exp (((if j.1 then 1 else 0 : ℝ) * Real.pi : ℂ) * Complex.I) =
        (arm_σ j.1 : ℂ) := by
      cases hj : j.1
      · simp [arm_σ]
      · simp [arm_σ, one_mul, Complex.exp_pi_mul_I]
    have harctan : Complex.exp (((arm_σ j.1 * Real.arctan (τ₀ * r) : ℝ) : ℂ) * Complex.I) =
        ((1 : ℂ) + (arm_σ j.1 : ℂ) * ((τ₀ * r : ℝ) : ℂ) * Complex.I) /
          ((Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ) := by
      rw [Complex.exp_ofReal_mul_I]
      have hcos : Real.cos (arm_σ j.1 * Real.arctan (τ₀ * r)) = 1 / Real.sqrt (1 + (τ₀ * r) ^ 2) := by
        cases j.1 <;> simp [arm_σ, Real.cos_arctan]
      have hsin : Real.sin (arm_σ j.1 * Real.arctan (τ₀ * r)) =
          arm_σ j.1 * (τ₀ * r) / Real.sqrt (1 + (τ₀ * r) ^ 2) := by
        cases j.1 <;> simp [arm_σ, Real.sin_arctan, neg_div]
      rw [hcos, hsin, show 1 + (τ₀ * r) ^ 2 = 1 + τ₀ ^ 2 * r ^ 2 by ring]
      push_cast
      field_simp [hsqrt_pos.ne']
    rw [hsign, harctan]
  rw [arm, mul_pow, hρ_pow, hexp_pow]
  dsimp [Mb_gen]
  have hden1 : (1 - Complex.I * (τ₀ : ℂ) * ((arm_σ j.1 * r : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  rw [eq_div_iff hden1]
  have hsq_c : ((Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ) ^ 2 =
      ((1 + τ₀ ^ 2 * r ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hsq_pos.le]
  have hσ_c : (arm_σ j.1 : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, arm_σ_sq]; norm_num
  have hc_sqrt_ne : ((Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  rw [show ((arm_σ j.1 * r : ℝ) : ℂ) = (arm_σ j.1 : ℂ) * (r : ℂ) by push_cast; ring,
    show ((r / Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ) =
      (r : ℂ) / ((Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ) by push_cast; ring]
  generalize hS_eq : ((Real.sqrt (1 + τ₀ ^ 2 * r ^ 2) : ℝ) : ℂ) = S at hsq_c hc_sqrt_ne ⊢
  field_simp [hc_sqrt_ne]
  push_cast at hsq_c ⊢
  cases j.1
  · simp only [arm_σ, hsq_c, Bool.false_eq_true, ↓reduceIte]
    push_cast
    linear_combination -((r : ℂ) ^ 3 * (τ₀ : ℂ) ^ 2) * Complex.I_sq
  · simp only [arm_σ, hsq_c, ↓reduceIte]
    push_cast
    linear_combination ((r : ℂ) ^ 3 * (τ₀ : ℂ) ^ 2) * Complex.I_sq

private lemma Mb_gen_injOn_real (τ₀ : ℝ) :
    Set.InjOn (fun s : ℝ => Mb_gen τ₀ (s : ℂ)) Set.univ := by
  intro s1 _ s2 _ h
  dsimp [Mb_gen] at h
  have hd1 : (1 - Complex.I * (τ₀ : ℂ) * (s1 : ℂ)) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this
  have hd2 : (1 - Complex.I * (τ₀ : ℂ) * (s2 : ℂ)) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this
  rw [div_eq_div_iff hd1 hd2] at h
  have hs : (s1 : ℂ) = (s2 : ℂ) := by linear_combination h
  exact Complex.ofReal_inj.mp hs

private lemma arm_inj {τ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {j1 j2 : Bool × Fin n} {r1 r2 : ℝ} (hr1 : r1 ∈ Ioc (0 : ℝ) 3) (hr2 : r2 ∈ Ioc (0 : ℝ) 3)
    (heq : arm τ₀ n j1 r1 = arm τ₀ n j2 r2) : j1 = j2 ∧ r1 = r2 := by
  have hpow : (arm τ₀ n j1 r1) ^ n = (arm τ₀ n j2 r2) ^ n := congrArg (· ^ n) heq
  rw [arm_pow_eq hn hr1.1 j1, arm_pow_eq hn hr2.1 j2] at hpow
  have hs : arm_σ j1.1 * r1 = arm_σ j2.1 * r2 :=
    Mb_gen_injOn_real τ₀ (Set.mem_univ _) (Set.mem_univ _) hpow
  have hr_eq : r1 = r2 := by
    have ha := congrArg abs hs
    simpa [abs_mul, arm_σ_abs, abs_of_pos hr1.1, abs_of_pos hr2.1] using ha
  subst hr_eq
  have hb_eq : j1.1 = j2.1 := by
    have hσ := mul_right_cancel₀ hr1.1.ne' hs
    cases h1 : j1.1 <;> cases h2 : j2.1 <;> simp [arm_σ, h1, h2] at hσ <;> try rfl
    all_goals norm_num at hσ
  have hρ_ne : (arm_ρ τ₀ n r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (arm_ρ_pos hn hr1.1).ne'
  have hexp_eq : Complex.exp ((arm_α τ₀ n j1 r1 : ℂ) * Complex.I) =
      Complex.exp ((arm_α τ₀ n j2 r1 : ℂ) * Complex.I) := by
    dsimp [arm] at heq
    exact mul_left_cancel₀ hρ_ne heq
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
  obtain ⟨m, hm⟩ := hexp_eq
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, Complex.intCast_im, zero_mul, sub_zero,
    Complex.intCast_re, mul_re, Complex.re_ofReal_mul] at him
  -- Better: rewrite with Complex.im explicitly via ring/simp
  have hdif_eq : arm_α τ₀ n j1 r1 - arm_α τ₀ n j2 r1 = (m : ℝ) * (2 * Real.pi) := by
    have hm_im : ((arm_α τ₀ n j1 r1 : ℂ) * Complex.I).im =
        ((arm_α τ₀ n j2 r1 : ℂ) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I)).im :=
      congrArg Complex.im hm
    have hi1 : ∀ x : ℝ, ((x : ℂ) * Complex.I).im = x := fun x => by simp
    have hi2 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, hi1]
    rw [Complex.add_im, hi1, hi1, hi2] at hm_im
    linarith
  have hk_diff : (j1.2 : ℝ) - (j2.2 : ℝ) = (m : ℝ) * (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < n).ne'
    have hπ_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hmul : (arm_α τ₀ n j1 r1 - arm_α τ₀ n j2 r1) * (n : ℝ) / (2 * Real.pi) =
        (j1.2 : ℝ) - (j2.2 : ℝ) := by
      dsimp [arm_α, arm_φ₀]
      rw [hb_eq]
      field_simp [hn_ne, hπ_ne]
      ring
    rw [hdif_eq] at hmul
    field_simp [hπ_ne] at hmul
    linarith
  have hk_int : (j1.2 : ℤ) - (j2.2 : ℤ) = m * (n : ℤ) := by exact_mod_cast hk_diff
  have hm0 : m = 0 := by
    by_contra hm_ne
    have h1 : (j1.2 : ℤ) < (n : ℤ) := by exact_mod_cast j1.2.isLt
    have h2 : (j2.2 : ℤ) < (n : ℤ) := by exact_mod_cast j2.2.isLt
    rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt
    · have : m * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
      omega
    · have : (n : ℤ) ≤ m * (n : ℤ) := by nlinarith
      omega
  rw [hm0, zero_mul, sub_eq_zero] at hk_int
  have hk_eq : j1.2 = j2.2 := Fin.ext (by exact_mod_cast hk_int)
  exact ⟨Prod.ext hb_eq hk_eq, rfl⟩

private lemma arm_surj {τ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz0 : z ≠ 0)
    (hzn : z ^ n ∈ Mb_gen τ₀ '' Ib_set) :
    ∃ j : Bool × Fin n, ∃ r ∈ Ioc (0 : ℝ) 3, arm τ₀ n j r = z := by
  obtain ⟨w, hw, hwz⟩ := hzn
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [Mb_gen] at hwz
    exact hz0 ((pow_eq_zero_iff (by omega : n ≠ 0)).mp hwz.symm)
  have hw_re_ne : w.re ≠ 0 := by
    intro h0
    apply hw0
    exact Complex.ext h0 hw.1
  let r : ℝ := |w.re|
  have hr_mem : r ∈ Ioc (0 : ℝ) 3 := ⟨abs_pos.mpr hw_re_ne, hw.2⟩
  let b : Bool := decide (w.re < 0)
  have hwr : (arm_σ b * r : ℝ) = w.re := by
    dsimp [b, r, arm_σ]
    split_ifs with h
    · rw [decide_eq_true_iff] at h; rw [abs_of_neg h]; ring
    · simp only [decide_eq_true_eq, not_lt] at h; rw [abs_of_nonneg h]; ring
  have hw_eq : ((arm_σ b * r : ℝ) : ℂ) = w :=
    Complex.ext (by rw [Complex.ofReal_re, hwr]) (by rw [Complex.ofReal_im, hw.1])
  let z₀ : ℂ := arm τ₀ n (b, ⟨0, hn⟩) r
  have hz₀_pow : z₀ ^ n = z ^ n := by
    rw [arm_pow_eq hn hr_mem.1, hw_eq, hwz]
  have hz₀_ne : z₀ ≠ 0 := by
    dsimp [z₀, arm]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (arm_ρ_pos hn hr_mem.1).ne') (Complex.exp_ne_zero _)
  let u : ℂ := z / z₀
  have hu_pow : u ^ n = 1 := by
    dsimp [u]; rw [div_pow, ← hz₀_pow, div_self (pow_ne_zero n hz₀_ne)]
  have hu_norm : ‖u‖ = 1 := by
    have hnp : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu_pow, norm_one]
    rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
    · exfalso
      have := pow_lt_one₀ (norm_nonneg u) hlt (by omega : n ≠ 0)
      linarith
    · exact heq
    · exfalso
      have := one_lt_pow₀ hgt (by omega : n ≠ 0)
      linarith
  have hu_exp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    simpa [hu_norm] using Complex.norm_mul_exp_arg_mul_I u
  have hexp_n : Complex.exp ((n : ℂ) * ((Complex.arg u : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hu_exp, hu_pow]
  rw [Complex.exp_eq_one_iff] at hexp_n
  obtain ⟨m, hm⟩ := hexp_n
  have hm_im : n * Complex.arg u = (m : ℝ) * (2 * Real.pi) := by
    have h0 := congrArg Complex.im hm
    have hi1 : ∀ x : ℝ, ((x : ℂ) * Complex.I).im = x := fun x => by simp
    have hi2 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
      have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, hi1]
    have hL : ((n : ℂ) * ((Complex.arg u : ℂ) * Complex.I)).im = (n : ℝ) * Complex.arg u := by
      have : (n : ℂ) * ((Complex.arg u : ℂ) * Complex.I) =
          ((((n : ℝ) * Complex.arg u : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [this, hi1]
    rw [hL, hi2] at h0
    exact h0
  have hn_pos_i : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  let k_nat : ℕ := (m % (n : ℤ)).toNat
  have hk_lt : k_nat < n := by
    have hnn := Int.emod_nonneg m hn_pos_i.ne'
    have hlt := Int.emod_lt_of_pos m hn_pos_i
    omega
  let k : Fin n := ⟨k_nat, hk_lt⟩
  have hk_coe : (k : ℤ) = m % (n : ℤ) := by
    dsimp [k, k_nat]
    exact Int.toNat_of_nonneg (Int.emod_nonneg m hn_pos_i.ne')
  have hu_k : u = Complex.exp ((2 * (k : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I) := by
    rw [← hu_exp, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m / (n : ℤ), ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hdiv : (m : ℝ) = ((m / (n : ℤ) : ℤ) : ℝ) * (n : ℝ) + (k : ℝ) := by
      have hi : m = (m / (n : ℤ)) * (n : ℤ) + m % (n : ℤ) := by
        simpa [mul_comm] using (Int.mul_ediv_add_emod m (n : ℤ)).symm
      rw [← hk_coe] at hi
      exact_mod_cast hi
    have harg_real : Complex.arg u =
        2 * (k : ℝ) * Real.pi / (n : ℝ) + ((m / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1 : (n : ℝ) * Complex.arg u = (m : ℝ) * (2 * Real.pi) := hm_im
      rw [hdiv] at h1
      field_simp [hn_ne] at h1 ⊢
      linarith
    calc ((Complex.arg u : ℂ) * Complex.I)
        = (((2 * (k : ℝ) * Real.pi / (n : ℝ) + ((m / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
            rw [harg_real]
      _ = (2 * (k : ℝ) * Real.pi / (n : ℝ) : ℂ) * Complex.I +
            ((m / (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  refine ⟨(b, k), r, hr_mem, ?_⟩
  have hsplit : arm τ₀ n (b, k) r = z₀ * u := by
    dsimp [arm, z₀]
    rw [hu_k, mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [arm_α, arm_φ₀]
    push_cast
    ring
  rw [hsplit]
  exact mul_div_cancel₀ z hz₀_ne

private lemma N_eq_sum_arms {τ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (θ h : ℝ) (hh : h ≠ 0)
    (hfin : ∀ j : Bool × Fin n, {r ∈ Ioc (0 : ℝ) 3 |
      (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}.Finite) :
    (({x : ℝ | ((X ^ n : ℂ[X]).eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈
        Mb_gen τ₀ '' Ib_set}).ncard : ℝ) =
      ∑ j : Bool × Fin n, (({r ∈ Ioc (0 : ℝ) 3 |
        (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
  let L : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  let T : Set ((Bool × Fin n) × ℝ) :=
    {p | p.2 ∈ Ioc (0 : ℝ) 3 ∧ (arm τ₀ n p.1 p.2 * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
  have hcongr_nat :
      ({x : ℝ | ((X ^ n : ℂ[X]).eval (L x)) ∈ Mb_gen τ₀ '' Ib_set}).ncard = T.ncard := by
    have hT_eq : T = ⋃ j : Bool × Fin n, (fun r => (j, r)) ''
        {r ∈ Ioc (0 : ℝ) 3 | (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h} := by
      ext ⟨j, r⟩
      simp [T]
    have hL_mul_eq : ∀ x : ℝ, L x * Complex.exp (-(θ : ℂ) * Complex.I) = (x : ℂ) + (h : ℂ) * Complex.I := by
      intro x
      dsimp [L]
      calc Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I) *
            Complex.exp (-(θ : ℂ) * Complex.I)
          = (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) *
              ((x : ℂ) + (h : ℂ) * Complex.I) := by ring
        _ = Complex.exp ((θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I) *
              ((x : ℂ) + (h : ℂ) * Complex.I) := by rw [← Complex.exp_add]
        _ = (x : ℂ) + (h : ℂ) * Complex.I := by simp
    have hL_inj : Function.Injective L := by
      intro x1 x2 hx
      have hre := congrArg (fun z => (z * Complex.exp (-(θ : ℂ) * Complex.I)).re) hx
      rw [hL_mul_eq x1, hL_mul_eq x2] at hre
      simpa using hre
    have hL_im : ∀ x : ℝ, (L x * Complex.exp (-(θ : ℂ) * Complex.I)).im = h := fun x => by
      rw [hL_mul_eq x]; simp
    have hL_ne : ∀ x : ℝ, L x ≠ 0 := by
      intro x hx0
      have him := hL_im x
      rw [hx0, zero_mul, Complex.zero_im] at him
      exact hh him.symm
    have hX : ∀ z : ℂ, (X ^ n : ℂ[X]).eval z = z ^ n := fun z => by
      simp [Polynomial.eval_pow, Polynomial.eval_X]
    refine Set.ncard_congr (fun x (hx : (X ^ n : ℂ[X]).eval (L x) ∈ Mb_gen τ₀ '' Ib_set) =>
        let hx' : (L x) ^ n ∈ Mb_gen τ₀ '' Ib_set := by simpa [hX] using hx
        let hsurj := arm_surj hn (hL_ne x) hx'
        (Classical.choose hsurj, Classical.choose (Classical.choose_spec hsurj)))
      (fun x hx => by
        let hx' : (L x) ^ n ∈ Mb_gen τ₀ '' Ib_set := by simpa [hX] using hx
        let hsurj := arm_surj hn (hL_ne x) hx'
        have hs1 := Classical.choose_spec (Classical.choose_spec hsurj)
        refine ⟨hs1.1, ?_⟩
        rw [hs1.2]
        exact hL_im x)
      (fun x1 x2 hx1 hx2 heq => by
        let hx1' : (L x1) ^ n ∈ Mb_gen τ₀ '' Ib_set := by simpa [hX] using hx1
        let hx2' : (L x2) ^ n ∈ Mb_gen τ₀ '' Ib_set := by simpa [hX] using hx2
        have h1 := (Classical.choose_spec (Classical.choose_spec (arm_surj hn (hL_ne x1) hx1'))).2
        have h2 := (Classical.choose_spec (Classical.choose_spec (arm_surj hn (hL_ne x2) hx2'))).2
        have harm_eq : arm τ₀ n (Classical.choose (arm_surj hn (hL_ne x1) hx1'))
            (Classical.choose (Classical.choose_spec (arm_surj hn (hL_ne x1) hx1'))) =
            arm τ₀ n (Classical.choose (arm_surj hn (hL_ne x2) hx2'))
            (Classical.choose (Classical.choose_spec (arm_surj hn (hL_ne x2) hx2'))) := by
          have heq1 := congr_arg Prod.fst heq
          have heq2 := congr_arg Prod.snd heq
          exact congr_arg₂ (arm τ₀ n) heq1 heq2
        rw [h1, h2] at harm_eq
        exact hL_inj harm_eq)
      (fun p hp => by
        let z : ℂ := arm τ₀ n p.1 p.2
        have hz_mem : z ^ n ∈ Mb_gen τ₀ '' Ib_set := by
          rw [arm_pow_eq hn hp.1.1]
          exact ⟨((arm_σ p.1.1 * p.2 : ℝ) : ℂ), ⟨by simp, by
            simpa [abs_mul, arm_σ_abs, abs_of_pos hp.1.1] using hp.1.2⟩, rfl⟩
        let x : ℝ := (z * Complex.exp (-(θ : ℂ) * Complex.I)).re
        have hLx : L x = z := by
          have hz_eq : (x : ℂ) + (h : ℂ) * Complex.I = z * Complex.exp (-(θ : ℂ) * Complex.I) :=
            Complex.ext (by simp [x]) (by simpa using hp.2.symm)
          dsimp [L]
          rw [hz_eq]
          calc Complex.exp ((θ : ℂ) * Complex.I) * (z * Complex.exp (-(θ : ℂ) * Complex.I))
              = (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) * z := by ring
            _ = z := by rw [← Complex.exp_add]; simp
        have hx_mem : (X ^ n : ℂ[X]).eval (L x) ∈ Mb_gen τ₀ '' Ib_set := by
          rw [hX, hLx]; exact hz_mem
        refine ⟨x, hx_mem, ?_⟩
        let hx_mem' : (L x) ^ n ∈ Mb_gen τ₀ '' Ib_set := by simpa [hX] using hx_mem
        let hsurj := arm_surj hn (hL_ne x) hx_mem'
        have h1 := (Classical.choose_spec (Classical.choose_spec hsurj)).1
        have h2 := (Classical.choose_spec (Classical.choose_spec hsurj)).2
        have harm : arm τ₀ n (Classical.choose hsurj) (Classical.choose (Classical.choose_spec hsurj)) =
            arm τ₀ n p.1 p.2 := h2.trans hLx
        obtain ⟨hj, hr⟩ := arm_inj hn h1 hp.1 harm
        exact Prod.ext hj hr)
  have hT_union : T.ncard = ∑ j : Bool × Fin n,
      ({r ∈ Ioc (0 : ℝ) 3 | (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard := by
    let A : (Bool × Fin n) → Set ((Bool × Fin n) × ℝ) := fun j =>
      (fun r => (j, r)) '' {r ∈ Ioc (0 : ℝ) 3 | (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}
    have hT_eq : T = ⋃ j ∈ (Finset.univ : Finset (Bool × Fin n)), A j := by
      ext ⟨j, r⟩
      simp [T, A]
    rw [hT_eq, ncard_iUnion_finset]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact Set.InjOn.ncard_image (fun r1 _ r2 _ hr => (Prod.ext_iff.mp hr).2)
    · intro j1 j2 hj_ne
      rw [Set.disjoint_left]
      rintro ⟨j, r⟩ ⟨r1, _, hr1⟩ ⟨r2, _, hr2⟩
      simp only [Prod.mk.injEq] at hr1 hr2
      exact hj_ne (hr1.1.trans hr2.1.symm)
    · intro j _
      exact (hfin j).image _
  rw [hcongr_nat, hT_union, Nat.cast_sum]

private lemma arm_im_eq (τ₀ : ℝ) (n : ℕ) (j : Bool × Fin n) (θ r : ℝ) :
    (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im =
      arm_ρ τ₀ n r * Real.sin (arm_α τ₀ n j r - θ) := by
  have heq : arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I) =
      (arm_ρ τ₀ n r : ℂ) * Complex.exp (((arm_α τ₀ n j r - θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [arm]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

private lemma arm_hasDerivAt {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {n : ℕ} (hn : 1 ≤ n)
    (j : Bool × Fin n) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => (arm τ₀ n j t * Complex.exp (-(θ : ℂ) * Complex.I)).im)
      (arm_g τ₀ n r * Real.sin (arm_ψ τ₀ n j r - θ)) r := by
  have hfun : (fun t => (arm τ₀ n j t * Complex.exp (-(θ : ℂ) * Complex.I)).im) =
      fun t => arm_ρ τ₀ n t * Real.sin (arm_α τ₀ n j t - θ) := by
    ext t; exact arm_im_eq τ₀ n j θ t
  rw [hfun]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < 1 + τ₀ ^ 2 * r ^ 2 := by positivity
  let u : ℝ → ℝ := fun t => t / Real.sqrt (1 + τ₀ ^ 2 * t ^ 2)
  have hu_eq : u = fun t => t * (1 + τ₀ ^ 2 * t ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext t
    dsimp [u]
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
  have hquad_d : HasDerivAt (fun t : ℝ => 1 + τ₀ ^ 2 * t ^ 2) (2 * τ₀ ^ 2 * r) r :=
    ((hasDerivAt_const r (1 : ℝ)).add (((hasDerivAt_id r).pow 2).const_mul (τ₀ ^ 2))).congr_deriv (by dsimp; ring)
  have hqneg_d : HasDerivAt (fun t : ℝ => (1 + τ₀ ^ 2 * t ^ 2) ^ (-(1 / 2 : ℝ)))
      (-(τ₀ ^ 2 * r) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(3 / 2 : ℝ))) r := by
    refine (hquad_d.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hq.ne')).congr_deriv ?_
    have hpow : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hpow]; ring
  have hu_d : HasDerivAt u ((1 + τ₀ ^ 2 * r ^ 2) ^ (-(3 / 2 : ℝ))) r := by
    rw [hu_eq]
    refine ((hasDerivAt_id r).mul hqneg_d).congr_deriv ?_
    have hrel : (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + τ₀ ^ 2 * r ^ 2) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => rw [show -(1 / 2 : ℝ) = 1 + (-(3 / 2 : ℝ)) by norm_num, Real.rpow_add hq, Real.rpow_one]
    dsimp
    rw [hrel]
    ring
  have hu_pos : 0 < u r := div_pos hr (Real.sqrt_pos.mpr hq)
  have hρ_d : HasDerivAt (arm_ρ τ₀ n)
      (arm_g τ₀ n r * Real.cos (arm_σ j.1 * Real.arctan (τ₀ * r))) r := by
    refine (hu_d.rpow_const (p := 1 / (n : ℝ)) (Or.inl hu_pos.ne')).congr_deriv ?_
    have hcos : Real.cos (arm_σ j.1 * Real.arctan (τ₀ * r)) =
        (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ)) := by
      have hc : Real.cos (arm_σ j.1 * Real.arctan (τ₀ * r)) = 1 / Real.sqrt (1 + (τ₀ * r) ^ 2) := by
        cases j.1 <;> simp [arm_σ, Real.cos_arctan]
      rw [hc, show 1 + (τ₀ * r) ^ 2 = 1 + τ₀ ^ 2 * r ^ 2 by ring, Real.sqrt_eq_rpow,
        div_eq_mul_inv (1 : ℝ), one_mul, ← Real.rpow_neg hq.le]
    rw [hcos]
    dsimp [arm_g, u]
    rw [Real.div_rpow hr.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le,
      div_eq_mul_inv (r ^ (1 / (n : ℝ) - 1)), ← Real.rpow_neg hq.le]
    calc (1 + τ₀ ^ 2 * r ^ 2) ^ (-(3 / 2 : ℝ)) * (1 / (n : ℝ)) *
          (r ^ (1 / (n : ℝ) - 1) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 * (1 / (n : ℝ) - 1))))
        = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) *
            ((1 + τ₀ ^ 2 * r ^ 2) ^ (-(3 / 2 : ℝ)) *
              (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 * (1 / (n : ℝ) - 1)))) := by ring
      _ = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) *
            (1 + τ₀ ^ 2 * r ^ 2) ^ (-(3 / 2 : ℝ) + -(1 / 2 * (1 / (n : ℝ) - 1))) := by
          rw [← Real.rpow_add hq]
      _ = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) *
            (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2 + -(1 / 2 : ℝ)) := by
          congr 2; ring
      _ = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) *
            ((1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) *
              (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.rpow_add hq]
      _ = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) *
            (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) *
              (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ)) := by ring
  have hα_d : HasDerivAt (fun t => arm_α τ₀ n j t - θ)
      (arm_σ j.1 * (τ₀ / (n : ℝ)) / (1 + τ₀ ^ 2 * r ^ 2)) r := by
    have hat := ((hasDerivAt_id r).const_mul τ₀).arctan
    refine (((hasDerivAt_const r (arm_φ₀ n j)).add ((hat.const_mul (arm_σ j.1)).div_const (n : ℝ))).sub_const θ).congr_deriv ?_
    dsimp
    rw [show 1 + (τ₀ * r) ^ 2 = 1 + τ₀ ^ 2 * r ^ 2 by ring]
    ring
  have htot := hρ_d.mul hα_d.sin
  refine htot.congr_deriv ?_
  have hsin_eq : Real.sin (arm_σ j.1 * Real.arctan (τ₀ * r)) =
      arm_σ j.1 * (τ₀ * r) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have hs : Real.sin (arm_σ j.1 * Real.arctan (τ₀ * r)) =
        arm_σ j.1 * (τ₀ * r) / Real.sqrt (1 + (τ₀ * r) ^ 2) := by
      cases j.1 <;> simp [arm_σ, Real.sin_arctan, neg_div]
    rw [hs, show 1 + (τ₀ * r) ^ 2 = 1 + τ₀ ^ 2 * r ^ 2 by ring, Real.sqrt_eq_rpow,
      div_eq_mul_inv _ ((1 + τ₀ ^ 2 * r ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_neg hq.le]
  have hρ_α : arm_ρ τ₀ n r * (arm_σ j.1 * (τ₀ / (n : ℝ)) / (1 + τ₀ ^ 2 * r ^ 2)) =
      arm_g τ₀ n r * Real.sin (arm_σ j.1 * Real.arctan (τ₀ * r)) := by
    rw [hsin_eq]
    dsimp [arm_ρ, arm_g]
    rw [Real.div_rpow hr.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le,
      div_eq_mul_inv (r ^ (1 / (n : ℝ))), ← Real.rpow_neg hq.le]
    have hr_pow : r ^ (1 / (n : ℝ)) = r * r ^ (1 / (n : ℝ) - 1) := by
      conv_lhs => rw [show 1 / (n : ℝ) = 1 + (1 / (n : ℝ) - 1) by ring, Real.rpow_add hr, Real.rpow_one]
    have hq_pow : (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 * (1 / (n : ℝ)))) / (1 + τ₀ ^ 2 * r ^ 2) =
        (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv _ (1 + τ₀ ^ 2 * r ^ 2), ← Real.rpow_neg_one, ← Real.rpow_add hq, ← Real.rpow_add hq]
      congr 1; ring
    rw [hr_pow]
    calc (r * r ^ (1 / (n : ℝ) - 1) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 * (1 / (n : ℝ))))) *
          (arm_σ j.1 * (τ₀ / (n : ℝ)) / (1 + τ₀ ^ 2 * r ^ 2))
        = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (arm_σ j.1 * (τ₀ * r)) *
            ((1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 * (1 / (n : ℝ)))) / (1 + τ₀ ^ 2 * r ^ 2)) := by ring
      _ = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (arm_σ j.1 * (τ₀ * r)) *
            ((1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) *
              (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ))) := by rw [hq_pow]
      _ = (1 / (n : ℝ)) * r ^ (1 / (n : ℝ) - 1) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) *
            (arm_σ j.1 * (τ₀ * r) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
  rw [← mul_assoc (arm_ρ τ₀ n r), mul_comm (arm_ρ τ₀ n r) (Real.cos _), mul_assoc (Real.cos _), hρ_α]
  have hψ_add : arm_ψ τ₀ n j r - θ = (arm_α τ₀ n j r - θ) + arm_σ j.1 * Real.arctan (τ₀ * r) := by
    dsimp [arm_ψ, arm_α]; ring
  rw [hψ_add, Real.sin_add]
  ring

private lemma arm_fibre_integral {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ_le : τ₀ ≤ 1 / 1000)
    {n : ℕ} (hn : 6 ≤ n) (j : Bool × Fin n) (θ : ℝ) :
    Integrable (fun h : ℝ => (({r ∈ Ioc (0 : ℝ) 3 |
      (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)) ∧
      (∫ h : ℝ, (({r ∈ Ioc (0 : ℝ) 3 |
        (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) =
        ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)|) ∧
      (∀ h : ℝ, h ≠ 0 → {r ∈ Ioc (0 : ℝ) 3 |
        (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}.Finite) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  let f : ℝ → ℝ := fun r => (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im
  let f' : ℝ → ℝ := fun r => arm_g τ₀ n r * Real.sin (arm_ψ τ₀ n j r - θ)
  have hf_eq : f = fun r => arm_ρ τ₀ n r * Real.sin (arm_α τ₀ n j r - θ) := by
    ext r; exact arm_im_eq τ₀ n j θ r
  have hf_cont : ContinuousOn f (Icc 0 3) := by
    rw [hf_eq]
    refine ContinuousOn.mul ?_ ?_
    · refine ((continuousOn_id.div (ContinuousOn.sqrt (by fun_prop)) fun r _ =>
          (Real.sqrt_pos.mpr (by positivity)).ne').rpow_const fun r _ =>
        Or.inr (div_nonneg zero_le_one (Nat.cast_nonneg n)))
    · exact Real.continuous_sin.continuousOn.comp
        (((continuousOn_const.add ((continuousOn_const.mul (Real.continuous_arctan.continuousOn.comp
          (continuousOn_const.mul continuousOn_id) (mapsTo_univ _ _))).div_const _))).sub continuousOn_const)
        (mapsTo_univ _ _)
  have hf'_deriv : ∀ r ∈ Ioo (0 : ℝ) 3, HasDerivAt f (f' r) r := fun r hr =>
    arm_hasDerivAt hτ₀ hn1 j θ hr.1
  have hint_f' : IntervalIntegrable f' volume 0 3 := by
    have hrpow : IntervalIntegrable (fun r : ℝ => r ^ (1 / (n : ℝ) - 1)) volume 0 3 :=
      intervalIntegral.intervalIntegrable_rpow' (r := 1 / (n : ℝ) - 1) (by linarith [div_pos zero_lt_one hn_pos])
    have hcont_w : ContinuousOn (fun r : ℝ =>
        (1 / (n : ℝ)) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) *
          Real.sin (arm_ψ τ₀ n j r - θ)) (uIcc 0 3) := by
      refine ContinuousOn.mul ?_ (Real.continuous_sin.continuousOn.comp
        (((continuousOn_const.add (continuousOn_const.mul (Real.continuous_arctan.continuousOn.comp
          (continuousOn_const.mul continuousOn_id) (mapsTo_univ _ _))))).sub continuousOn_const)
        (mapsTo_univ _ _))
      exact ContinuousOn.const_mul ((by fun_prop : ContinuousOn (fun r : ℝ => 1 + τ₀ ^ 2 * r ^ 2) _).rpow_const
        fun r _ => Or.inl (by positivity)) _
    have hmul := hrpow.mul_continuousOn hcont_w
    convert hmul using 1
    ext r
    dsimp [f', arm_g]
    ring
  have hg_pos : ∀ r ∈ Ioo (0 : ℝ) 3, 0 < arm_g τ₀ n r := fun r hr => by
    dsimp [arm_g]
    exact mul_pos (mul_pos (div_pos zero_lt_one hn_pos) (Real.rpow_pos_of_pos hr.1 _))
      (Real.rpow_pos_of_pos (by positivity) _)
  have habs_f' : ∀ r ∈ Ioo (0 : ℝ) 3, |f' r| = arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)| :=
    fun r hr => by dsimp [f']; rw [abs_mul, abs_of_pos (hg_pos r hr)]
  rcases eq_or_lt_of_le hτ₀ with rfl | hτ_pos
  · -- τ₀ = 0: α and ψ are constant equal to arm_φ₀ n j
    have hψ_c : ∀ r, arm_ψ 0 n j r = arm_φ₀ n j := fun r => by simp [arm_ψ]
    have hα_c : ∀ r, arm_α 0 n j r = arm_φ₀ n j := fun r => by simp [arm_α]
    have hf_s : ∀ r, f r = r ^ (1 / (n : ℝ)) * Real.sin (arm_φ₀ n j - θ) := fun r => by
      rw [show f r = arm_ρ 0 n r * Real.sin (arm_α 0 n j r - θ) from congrFun hf_eq r, hα_c r]; simp [arm_ρ]
    rcases lt_trichotomy (Real.sin (arm_φ₀ n j - θ)) 0 with hneg | hzero | hpos
    · have hf'_np : ∀ r ∈ Ioo (0 : ℝ) 3, f' r ≤ 0 := fun r hr => by
        dsimp [f']; rw [hψ_c]; exact mul_nonpos_of_nonneg_of_nonpos (hg_pos r hr).le hneg.le
      have hanti : StrictAntiOn f (Icc 0 3) := by
        intro x hx y hy hxy
        rw [hf_s x, hf_s y]
        exact mul_lt_mul_of_neg_right (Real.rpow_lt_rpow hx.1 hxy (by positivity)) hneg
      have hres := integral_ncard_strictAnti (by norm_num : (0 : ℝ) ≤ 3) hf_cont hf'_deriv hint_f' hanti hf'_np
      have hioc_ioo : (fun h : ℝ => (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ)) =ᵐ[volume]
          (fun h : ℝ => (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)) := by
        have hsub : {h : ℝ | (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ) ≠
            (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)} ⊆ {f 3} := by
          intro h hne; by_contra hnot
          have heq : {r ∈ Ioc (0 : ℝ) 3 | f r = h} = {r ∈ Ioo (0 : ℝ) 3 | f r = h} := by
            ext r; simp only [mem_setOf_eq, mem_Ioc, mem_Ioo]; constructor
            · rintro ⟨⟨h1, h2⟩, hfr⟩
              exact ⟨⟨h1, lt_of_le_of_ne h2 (by rintro rfl; exact hnot (Set.mem_singleton_iff.mpr hfr.symm))⟩, hfr⟩
            · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, h2.le⟩, hfr⟩
          exact hne (by rw [heq])
        exact eventuallyEq_iff_exists_mem.mpr ⟨({f 3} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp),
          fun h hh => by by_contra hne; exact hh (hsub hne)⟩
      refine ⟨hres.1.congr hioc_ioo.symm, ?_, ?_⟩
      · rw [integral_congr_ae hioc_ioo, hres.2]
        exact setIntegral_congr_fun measurableSet_Ioo habs_f'
      · intro h _
        exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
          hanti.injOn (Ioc_subset_Icc_self hr1.1) (Ioc_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
    · have hf0 : ∀ r, f r = 0 := fun r => by rw [hf_s r, hzero, mul_zero]
      have hf'0 : ∀ r, f' r = 0 := fun r => by dsimp [f']; rw [hψ_c, hzero, mul_zero]
      have hae : (fun h : ℝ => (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ)) =ᵐ[volume] 0 := by
        refine eventuallyEq_iff_exists_mem.mpr ⟨({0} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), ?_⟩
        intro h hh
        have hempty : {r ∈ Ioc (0 : ℝ) 3 | f r = h} = ∅ := by
          ext r; simp [hf0 r, Ne.symm hh]
        dsimp only
        rw [hempty, Set.ncard_empty, Nat.cast_zero, Pi.zero_apply]
      refine ⟨(MeasureTheory.integrable_zero ℝ ℝ volume : Integrable (fun _ : ℝ => (0 : ℝ)) volume).congr hae.symm, ?_, ?_⟩
      · rw [integral_congr_ae hae]
        simp only [Pi.zero_apply, integral_zero]
        symm
        calc ∫ r in Ioo (0 : ℝ) 3, arm_g 0 n r * |Real.sin (arm_ψ 0 n j r - θ)|
            = ∫ r in Ioo (0 : ℝ) 3, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioo fun r _ => by
                rw [hψ_c, hzero, abs_zero, mul_zero]
          _ = 0 := by simp
      · intro h hh
        have hempty : {r ∈ Ioc (0 : ℝ) 3 | f r = h} = ∅ := by
          ext r; simp [hf0 r, Ne.symm hh]
        rw [hempty]; exact Set.finite_empty
    · have hf'_nn : ∀ r ∈ Ioo (0 : ℝ) 3, 0 ≤ f' r := fun r hr => by
        dsimp [f']; rw [hψ_c]; exact mul_nonneg (hg_pos r hr).le hpos.le
      have hmono : StrictMonoOn f (Icc 0 3) := by
        intro x hx y hy hxy
        rw [hf_s x, hf_s y]
        exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hx.1 hxy (by positivity)) hpos
      have hres := integral_ncard_strictMono (by norm_num : (0 : ℝ) ≤ 3) hf_cont hf'_deriv hint_f' hmono hf'_nn
      have hioc_ioo : (fun h : ℝ => (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ)) =ᵐ[volume]
          (fun h : ℝ => (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)) := by
        have hsub : {h : ℝ | (({r ∈ Ioc (0 : ℝ) 3 | f r = h}).ncard : ℝ) ≠
            (({r ∈ Ioo (0 : ℝ) 3 | f r = h}).ncard : ℝ)} ⊆ {f 3} := by
          intro h hne; by_contra hnot
          have heq : {r ∈ Ioc (0 : ℝ) 3 | f r = h} = {r ∈ Ioo (0 : ℝ) 3 | f r = h} := by
            ext r; simp only [mem_setOf_eq, mem_Ioc, mem_Ioo]; constructor
            · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, lt_of_le_of_ne h2 (by rintro rfl; exact hnot (Set.mem_singleton_iff.mpr hfr.symm))⟩, hfr⟩
            · rintro ⟨⟨h1, h2⟩, hfr⟩; exact ⟨⟨h1, h2.le⟩, hfr⟩
          exact hne (by rw [heq])
        exact eventuallyEq_iff_exists_mem.mpr ⟨({f 3} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp),
          fun h hh => by by_contra hne; exact hh (hsub hne)⟩
      refine ⟨hres.1.congr hioc_ioo.symm, ?_, ?_⟩
      · rw [integral_congr_ae hioc_ioo, hres.2]
        exact setIntegral_congr_fun measurableSet_Ioo habs_f'
      · intro h _
        exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
          hmono.injOn (Ioc_subset_Icc_self hr1.1) (Ioc_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
  · -- 0 < τ₀: use integral_ncard_one_turning
    have hψ_cont : ContinuousOn (arm_ψ τ₀ n j) (Icc 0 3) :=
      continuousOn_const.add (continuousOn_const.mul (Real.continuous_arctan.continuousOn.comp
        (continuousOn_const.mul continuousOn_id) (mapsTo_univ _ _)))
    have hψ_mono : StrictMonoOn (arm_ψ τ₀ n j) (Icc 0 3) ∨ StrictAntiOn (arm_ψ τ₀ n j) (Icc 0 3) := by
      cases hj : j.1
      · left
        intro x _ y _ hxy
        dsimp [arm_ψ, arm_σ]
        rw [hj]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt := Real.arctan_strictMono (mul_lt_mul_of_pos_left hxy hτ_pos)
        nlinarith [show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity]
      · right
        intro x _ y _ hxy
        dsimp [arm_ψ, arm_σ]
        rw [hj]; simp only [↓reduceIte]
        have hlt := Real.arctan_strictMono (mul_lt_mul_of_pos_left hxy hτ_pos)
        nlinarith [show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity]
    have hψ_range : |arm_ψ τ₀ n j 3 - arm_ψ τ₀ n j 0| ≤ Real.pi / 2 := by
      dsimp [arm_ψ]
      rw [mul_zero, Real.arctan_zero, mul_zero, add_zero, add_sub_cancel_left,
        abs_mul, abs_mul, arm_σ_abs, one_mul,
        abs_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ)),
        abs_of_nonneg (Real.arctan_nonneg.mpr (mul_nonneg hτ_pos.le (by norm_num)))]
      have h1n : (1 + 1 / (n : ℝ)) ≤ 7 / 6 := by
        have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : 1 / (n : ℝ) ≤ 1 / 6 := div_le_div_of_nonneg_left zero_le_one (by norm_num) this
        linarith
      have hat : Real.arctan (τ₀ * 3) < Real.pi / 4 := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono (by linarith)
      calc (1 + 1 / (n : ℝ)) * Real.arctan (τ₀ * 3)
          ≤ (7 / 6) * (Real.pi / 4) :=
            mul_le_mul h1n hat.le (Real.arctan_nonneg.mpr (by positivity)) (by norm_num)
        _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hres := integral_ncard_one_turning (arm_g τ₀ n) θ hf_cont hψ_cont hf'_deriv
      (fun _ _ => rfl) hg_pos hψ_mono hψ_range hint_f'
    refine ⟨hres.1, ?_, ?_⟩
    · rw [hres.2.2]
      exact setIntegral_congr_fun measurableSet_Ioo habs_f'
    · -- Finiteness of each fibre via at most 1 interior critical point
      intro h _
      have h3 : {r ∈ Ioc (0 : ℝ) 3 | f r = h} ⊆ {3} ∪ {r ∈ Ioo (0 : ℝ) 3 | f r = h} := by
        rintro r ⟨⟨h1, h2⟩, hfr⟩
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, h2'⟩, hfr⟩
      refine Set.Finite.subset ?_ h3
      refine (Set.finite_singleton 3).union ?_
      -- Split Ioo 0 3 at any zero c of sin(ψ - θ)
      have hpiece_fin : ∀ {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb3 : b ≤ 3)
          (hnosin : ∀ r ∈ Ioo a b, Real.sin (arm_ψ τ₀ n j r - θ) ≠ 0),
          {r ∈ Ioo a b | f r = h}.Finite := by
        intro a b hab ha0 hb3 hnosin
        rcases eq_or_lt_of_le hab with rfl | _
        · simp
        have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
        have huIoo : ∀ r ∈ Ioo a b, uIcc r ((a + b) / 2) ⊆ Ioo a b := fun r hr x hx => by
          rw [Set.mem_uIcc] at hx
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hr.1, hmid.1], by linarith [hr.2, hmid.2]⟩
        have hsin_cont : ContinuousOn (fun r => Real.sin (arm_ψ τ₀ n j r - θ)) (Ioo a b) :=
          Real.continuous_sin.continuousOn.comp ((hψ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hb3))).sub
            continuousOn_const) (mapsTo_univ _ _)
        have hcsign : (∀ r ∈ Ioo a b, 0 < f' r) ∨ (∀ r ∈ Ioo a b, f' r < 0) := by
          rcases lt_or_gt_of_ne (hnosin ((a + b) / 2) hmid) with hneg | hpos
          · right; intro r hr
            have hs : Real.sin (arm_ψ τ₀ n j r - θ) < 0 := by
              by_contra hge; push Not at hge
              have hiv := intermediate_value_uIcc (hsin_cont.mono (huIoo r hr))
              have h0m : (0 : ℝ) ∈ uIcc (Real.sin (arm_ψ τ₀ n j r - θ))
                  (Real.sin (arm_ψ τ₀ n j ((a + b) / 2) - θ)) := by
                rw [uIcc_of_ge (hneg.le.trans hge)]; exact ⟨hneg.le, hge⟩
              obtain ⟨c, hc, hce⟩ := hiv h0m
              exact hnosin c ((huIoo r hr) hc) hce
            exact mul_neg_of_pos_of_neg (hg_pos r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩) hs
          · left; intro r hr
            have hs : 0 < Real.sin (arm_ψ τ₀ n j r - θ) := by
              by_contra hle; push Not at hle
              have hiv := intermediate_value_uIcc (hsin_cont.mono (huIoo r hr))
              have h0m : (0 : ℝ) ∈ uIcc (Real.sin (arm_ψ τ₀ n j r - θ))
                  (Real.sin (arm_ψ τ₀ n j ((a + b) / 2) - θ)) := by
                rw [uIcc_of_le (hle.trans hpos.le)]; exact ⟨hle, hpos.le⟩
              obtain ⟨c, hc, hce⟩ := hiv h0m
              exact hnosin c ((huIoo r hr) hc) hce
            exact mul_pos (hg_pos r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩) hs
        rcases hcsign with hpos | hneg
        · have hm : StrictMonoOn f (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b)
            (hf_cont.mono (Icc_subset_Icc ha0 hb3)) fun r hr => by
              rw [interior_Icc] at hr; rw [(hf'_deriv r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩).deriv]; exact hpos r hr
          exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
            hm.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
        · have ha : StrictAntiOn f (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b)
            (hf_cont.mono (Icc_subset_Icc ha0 hb3)) fun r hr => by
              rw [interior_Icc] at hr; rw [(hf'_deriv r ⟨lt_of_le_of_lt ha0 hr.1, lt_of_lt_of_le hr.2 hb3⟩).deriv]; exact hneg r hr
          exact Set.Subsingleton.finite fun r1 hr1 r2 hr2 =>
            ha.injOn (Ioo_subset_Icc_self hr1.1) (Ioo_subset_Icc_self hr2.1) (hr1.2.trans hr2.2.symm)
      by_cases hzero : ∃ c ∈ Ioo (0 : ℝ) 3, Real.sin (arm_ψ τ₀ n j c - θ) = 0
      · obtain ⟨c, hc, hc_sin⟩ := hzero
        rw [Real.sin_eq_zero_iff] at hc_sin
        obtain ⟨k, hk⟩ := hc_sin
        have hdiff_lt : ∀ r ∈ Ioo (0 : ℝ) 3, r ≠ c →
            0 < |arm_ψ τ₀ n j r - arm_ψ τ₀ n j c| ∧ |arm_ψ τ₀ n j r - arm_ψ τ₀ n j c| < Real.pi := by
          intro r hr hne
          have hne_ψ : arm_ψ τ₀ n j r ≠ arm_ψ τ₀ n j c := by
            rcases hψ_mono with hm | ha
            · rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact (hm (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hc) hlt).ne
              · exact (hm (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hr) hgt).ne'
            · rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact (ha (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hc) hlt).ne'
              · exact (ha (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hr) hgt).ne
          have hpos : 0 < |arm_ψ τ₀ n j r - arm_ψ τ₀ n j c| := abs_pos.mpr (sub_ne_zero.mpr hne_ψ)
          have hbd : |arm_ψ τ₀ n j r - arm_ψ τ₀ n j c| ≤ Real.pi / 2 := by
            rcases hψ_mono with hm | ha
            · have h0r := (hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hr) hr.1).le
              have hr3 := (hm (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr (by norm_num)) hr.2).le
              have h0c := (hm (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hc) hc.1).le
              have hc3 := (hm (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr (by norm_num)) hc.2).le
              rw [abs_le]; constructor <;> linarith [le_abs_self (arm_ψ τ₀ n j 3 - arm_ψ τ₀ n j 0)]
            · have h0r := (ha (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hr) hr.1).le
              have hr3 := (ha (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr (by norm_num)) hr.2).le
              have h0c := (ha (left_mem_Icc.mpr (by norm_num)) (Ioo_subset_Icc_self hc) hc.1).le
              have hc3 := (ha (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr (by norm_num)) hc.2).le
              rw [abs_le]; constructor <;>
                linarith [neg_le_abs (arm_ψ τ₀ n j 3 - arm_ψ τ₀ n j 0), hψ_range]
          exact ⟨hpos, lt_of_le_of_lt hbd (by linarith [Real.pi_pos])⟩
        have hno : ∀ (a b : ℝ), (∀ r ∈ Ioo a b, r ∈ Ioo (0 : ℝ) 3 ∧ r ≠ c) →
            ∀ r ∈ Ioo a b, Real.sin (arm_ψ τ₀ n j r - θ) ≠ 0 := by
          intro a b hab r hr h0
          obtain ⟨hpos, hlt⟩ := hdiff_lt r (hab r hr).1 (hab r hr).2
          rw [Real.sin_eq_zero_iff] at h0; obtain ⟨m, hm⟩ := h0
          have hd : arm_ψ τ₀ n j r - arm_ψ τ₀ n j c = ((m - k : ℤ) : ℝ) * Real.pi := by
            push_cast; linarith
          rw [hd, abs_mul, abs_of_pos Real.pi_pos] at hpos hlt
          have hmk : (m - k : ℤ) = 0 :=
            Int.abs_lt_one_iff.mp (by exact_mod_cast (show |((m - k : ℤ) : ℝ)| < 1 by nlinarith [Real.pi_pos]))
          rw [hmk, Int.cast_zero, abs_zero, zero_mul] at hpos
          exact lt_irrefl 0 hpos
        have h1f := hpiece_fin hc.1.le le_rfl hc.2.le
          (hno 0 c fun r hr => ⟨⟨hr.1, hr.2.trans hc.2⟩, hr.2.ne⟩)
        have h2f := hpiece_fin hc.2.le hc.1.le le_rfl
          (hno c 3 fun r hr => ⟨⟨hc.1.trans hr.1, hr.2⟩, hr.1.ne'⟩)
        have hsub_u : {r ∈ Ioo (0 : ℝ) 3 | f r = h} ⊆
            {c} ∪ ({r ∈ Ioo 0 c | f r = h} ∪ {r ∈ Ioo c 3 | f r = h}) := by
          rintro r ⟨⟨h1, h2⟩, hfr⟩
          rcases lt_trichotomy r c with hrc | rfl | hrc
          · exact Or.inr (Or.inl ⟨⟨h1, hrc⟩, hfr⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨⟨hrc, h2⟩, hfr⟩)
        exact ((Set.finite_singleton c).union (h1f.union h2f)).subset hsub_u
      · push Not at hzero
        exact hpiece_fin (by norm_num) le_rfl le_rfl hzero

private lemma arm_prod_integrable {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) {n : ℕ} (hn : 6 ≤ n) (j : Bool × Fin n) :
    Integrable (fun p : ℝ × ℝ => arm_g τ₀ n p.2 * |Real.sin (arm_ψ τ₀ n j p.2 - p.1)|)
      ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) 3))) := by
  have hn1 : 1 ≤ n := by omega
  have hg_int : IntegrableOn (arm_g τ₀ n) (Ioo (0 : ℝ) 3) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpow : IntervalIntegrable (fun r : ℝ => r ^ (1 / (n : ℝ) - 1)) volume 0 3 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith [div_pos zero_lt_one hn_pos])
    have hcont_w : ContinuousOn (fun r : ℝ =>
        (1 / (n : ℝ)) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2)) (uIcc 0 3) :=
      ContinuousOn.const_mul ((by fun_prop : ContinuousOn (fun r : ℝ => 1 + τ₀ ^ 2 * r ^ 2) _).rpow_const
        fun r _ => Or.inl (by positivity)) _
    have hmul := hrpow.mul_continuousOn hcont_w
    have hioc : IntegrableOn (arm_g τ₀ n) (Ioc (0 : ℝ) 3) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      convert hmul using 1
      ext r; dsimp [arm_g]; ring
    exact hioc.mono_set Ioo_subset_Ioc_self
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ => arm_g τ₀ n p.2 * |Real.sin (arm_ψ τ₀ n j p.2 - p.1)|)
      ((volume.restrict (Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Ioo (0 : ℝ) 3))) := by
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · refine ((measurable_const.mul (measurable_snd.pow_const _)).mul ?_)
      exact (measurable_const.add (measurable_const.mul (measurable_snd.pow_const 2))).pow_const _
    · have hψ_c : Continuous (fun p : ℝ × ℝ => arm_ψ τ₀ n j p.2 - p.1) :=
        (continuous_const.add (continuous_const.mul (Real.continuous_arctan.comp
          (continuous_const.mul continuous_snd)))).sub continuous_fst
      exact (Real.continuous_sin.comp hψ_c).abs.measurable
  rw [MeasureTheory.integrable_prod_iff' hm]
  refine ⟨Eventually.of_forall fun r => ?_, ?_⟩
  · have hbd : IntegrableOn (fun _ : ℝ => |arm_g τ₀ n r|) (Ioo (0 : ℝ) Real.pi) :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    refine hbd.mono' ?_ ?_
    · have hc_th : Continuous (fun θ : ℝ => arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)|) :=
        continuous_const.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id)).abs
      exact hc_th.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · refine IntegrableOn.congr_fun (hg_int.const_mul (2 : ℝ)) (fun r hr => ?_) measurableSet_Ioo
    have hnorm : (fun θ : ℝ => ‖arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)|‖) =
        fun θ => arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)| := by
      ext θ
      have hg_nn : 0 ≤ arm_g τ₀ n r := by
        dsimp [arm_g]
        exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _))
          (Real.rpow_nonneg (by positivity) _)
      rw [Real.norm_of_nonneg (mul_nonneg hg_nn (abs_nonneg _))]
    rw [hnorm, integral_const_mul, integral_abs_sin_sub_Ioo, mul_comm]

private lemma crofton_total_eval {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ_le : τ₀ ≤ 1 / 1000)
    {n : ℕ} (hn : 6 ≤ n) :
    let N : ℂ[X] → Set ℂ → ℝ → ℝ → ℝ := fun Q S θ h => (({x : ℝ | Q.eval
      (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) ∈ S}).ncard : ℝ)
    (∀ θ : ℝ, Integrable (fun h : ℝ => N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h)) ∧
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h)
        (Ioo (0 : ℝ) Real.pi) ∧
      (1 / 2 : ℝ) * (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h) =
        2 * ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) *
          (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) := by
  intro N
  have hn1 : 1 ≤ n := by omega
  have hfibre : ∀ θ (j : Bool × Fin n), _ := fun θ j => arm_fibre_integral hτ₀ hτ_le hn j θ
  have hθ_int : ∀ θ : ℝ, Integrable (fun h : ℝ => N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h) := by
    intro θ
    have hsum_int : Integrable (fun h : ℝ => ∑ j : Bool × Fin n, (({r ∈ Ioc (0 : ℝ) 3 |
        (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ)) :=
      integrable_finset_sum _ fun j _ => (hfibre θ j).1
    have hae : (fun h : ℝ => N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h) =ᵐ[volume]
        fun h : ℝ => ∑ j : Bool × Fin n, (({r ∈ Ioc (0 : ℝ) 3 |
          (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
      refine eventuallyEq_iff_exists_mem.mpr ⟨({0} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), ?_⟩
      intro h hh
      exact N_eq_sum_arms hn1 θ h hh fun j => (hfibre θ j).2.2 h hh
    exact hsum_int.congr hae.symm
  have houter_eq : ∀ θ : ℝ,
      ∫ h : ℝ, N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h =
        ∑ j : Bool × Fin n, ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)| := by
    intro θ
    have hae : (fun h : ℝ => N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h) =ᵐ[volume]
        fun h : ℝ => ∑ j : Bool × Fin n, (({r ∈ Ioc (0 : ℝ) 3 |
          (arm τ₀ n j r * Complex.exp (-(θ : ℂ) * Complex.I)).im = h}).ncard : ℝ) := by
      refine eventuallyEq_iff_exists_mem.mpr ⟨({0} : Set ℝ)ᶜ, mem_ae_iff.mpr (by simp), ?_⟩
      intro h hh
      exact N_eq_sum_arms hn1 θ h hh fun j => (hfibre θ j).2.2 h hh
    rw [integral_congr_ae hae, integral_finset_sum _ fun j _ => (hfibre θ j).1]
    exact Finset.sum_congr rfl fun j _ => (hfibre θ j).2.1
  have houter_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h)
      (Ioo (0 : ℝ) Real.pi) := by
    have hsum_int : IntegrableOn (fun θ : ℝ => ∑ j : Bool × Fin n,
        ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)|) (Ioo (0 : ℝ) Real.pi) :=
      integrable_finset_sum _ fun j _ => (arm_prod_integrable hτ₀ hn j).integral_prod_left
    exact hsum_int.congr_fun (fun θ _ => (houter_eq θ).symm) measurableSet_Ioo
  have heval : (1 / 2 : ℝ) * (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h) =
      2 * ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) *
        (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) := by
    have h1 : ∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, N (X ^ n) (Mb_gen τ₀ '' Ib_set) θ h =
        ∑ j : Bool × Fin n, ∫ θ in Ioo (0 : ℝ) Real.pi,
          ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)| := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ => houter_eq θ]
      exact integral_finset_sum _ fun j _ => (arm_prod_integrable hτ₀ hn j).integral_prod_left
    have h2 : ∀ j : Bool × Fin n,
        (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)|) =
          2 * ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r := by
      intro j
      rw [MeasureTheory.integral_integral_swap (arm_prod_integrable hτ₀ hn j)]
      calc ∫ r in Ioo (0 : ℝ) 3, ∫ θ in Ioo (0 : ℝ) Real.pi, arm_g τ₀ n r * |Real.sin (arm_ψ τ₀ n j r - θ)|
          = ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r * 2 := setIntegral_congr_fun measurableSet_Ioo fun r _ => by
              rw [integral_const_mul, integral_abs_sin_sub_Ioo]
        _ = 2 * ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r := by
              rw [integral_mul_const, mul_comm]
    rw [h1]
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have hpull : (n : ℝ) * ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r =
        ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) * (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      dsimp [arm_g]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn_ne]
    calc (1 / 2 : ℝ) * ((2 * (n : ℝ)) * (2 * ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r))
        = 2 * ((n : ℝ) * ∫ r in Ioo (0 : ℝ) 3, arm_g τ₀ n r) := by ring
      _ = 2 * ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) *
            (1 + τ₀ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) := by rw [hpull]
  exact ⟨hθ_int, houter_int, heval⟩

end HelpersAndArms

private theorem solution_aux :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro n hn τ hτ0 hτ_le
  dsimp only
  have h0_eq : Mb_gen 0 '' Ib_set = Ib_set := by
    ext w
    simp [Mb_gen, Ib_set]
  obtain ⟨h0_θ, h0_outer, h0_eval⟩ := crofton_total_eval (le_rfl : (0 : ℝ) ≤ 0) (by norm_num) hn
  obtain ⟨h1_θ, h1_outer, h1_eval⟩ := crofton_total_eval hτ0.le hτ_le hn
  rw [h0_eq] at h0_θ h0_outer h0_eval
  have hint_θ : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ =>
        (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Ib_set}).ncard : ℝ) -
        (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Mb_gen τ '' Ib_set}).ncard : ℝ)) :=
    Eventually.of_forall (fun (θ : ℝ) => (h0_θ θ).sub (h1_θ θ))
  have hint_outer : IntegrableOn (fun θ : ℝ => ∫ h : ℝ,
      (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Ib_set}).ncard : ℝ) -
      (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Mb_gen τ '' Ib_set}).ncard : ℝ))
      (Ioo (0 : ℝ) Real.pi) := by
    have hsub_int := h0_outer.sub h1_outer
    refine IntegrableOn.congr_fun hsub_int (fun (θ : ℝ) _ => ?_) measurableSet_Ioo
    exact (integral_sub (h0_θ θ) (h1_θ θ)).symm
  refine ⟨hint_θ, hint_outer, ?_⟩
  have hdiff_eval :
      (1 / 2 : ℝ) * (∫ (θ : ℝ) in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
        (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Ib_set}).ncard : ℝ) -
        (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Mb_gen τ '' Ib_set}).ncard : ℝ)) =
      2 * ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) *
        (1 - (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2)) := by
    have hsplit_inner : ∀ θ : ℝ,
        ∫ h : ℝ,
          (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Ib_set}).ncard : ℝ) -
          (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Mb_gen τ '' Ib_set}).ncard : ℝ) =
        (∫ h : ℝ, (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Ib_set}).ncard : ℝ)) -
        (∫ h : ℝ, (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Mb_gen τ '' Ib_set}).ncard : ℝ)) :=
      fun θ => integral_sub (h0_θ θ) (h1_θ θ)
    simp_rw [hsplit_inner]
    rw [integral_sub h0_outer h1_outer, mul_sub, h0_eval, h1_eval]
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hI0 : IntegrableOn (fun r : ℝ => r ^ (1 / (n : ℝ) - 1)) (Ioo (0 : ℝ) 3) := by
      have hrp := intervalIntegral.intervalIntegrable_rpow' (r := 1 / (n : ℝ) - 1)
        (by linarith [div_pos zero_lt_one hn_pos']) (a := 0) (b := 3)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hrp
      exact hrp.mono_set Ioo_subset_Ioc_self
    have hI1 : IntegrableOn (fun r : ℝ => r ^ (1 / (n : ℝ) - 1) * (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2))
        (Ioo (0 : ℝ) 3) := by
      refine hI0.mono' (by fun_prop) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun r hr => ?_
      have hq1 : 1 ≤ 1 + τ ^ 2 * r ^ 2 := by nlinarith [hr.1]
      have hle1 : (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hq1
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 + 1 / (n : ℝ))) (by norm_num))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg (by positivity) _))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _) hle1
    have hI0_simp : ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) * (1 + (0 : ℝ) ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) =
        ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) :=
      setIntegral_congr_fun measurableSet_Ioo fun r _ => by simp
    rw [hI0_simp, ← mul_sub, ← integral_sub hI0 hI1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    ring
  change (1 / 2 : ℝ) * (∫ θ in Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
    (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Ib_set}).ncard : ℝ) -
    (({x : ℝ | ((X ^ n : ℂ[X]).eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) ∈ Mb_gen τ '' Ib_set}).ncard : ℝ)) ≤
    12 * τ ^ 2
  rw [hdiff_eval]
  have hI_lhs : IntegrableOn (fun r : ℝ => r ^ (1 / (n : ℝ) - 1) *
      (1 - (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2))) (Ioo (0 : ℝ) 3) := by
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrp := intervalIntegral.intervalIntegrable_rpow' (r := 1 / (n : ℝ) - 1)
      (by linarith [div_pos zero_lt_one hn_pos']) (a := 0) (b := 3)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hrp
    refine (hrp.mono_set Ioo_subset_Ioc_self).mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun r hr => ?_
    have hq1 : 1 ≤ 1 + τ ^ 2 * r ^ 2 := by nlinarith [hr.1]
    have hle1 : (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq1
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 + 1 / (n : ℝ))) (by norm_num))
    have hnn_f : 0 ≤ 1 - (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) := sub_nonneg.mpr hle1
    have hle_1 : 1 - (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2) ≤ 1 := by
      linarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + τ ^ 2 * r ^ 2) (-(1 + 1 / (n : ℝ)) / 2)]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) hnn_f)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _) hle_1
  have hI_rhs : IntegrableOn (fun r : ℝ => ((1 + 1 / (n : ℝ)) / 2) * τ ^ 2 * r ^ (1 / (n : ℝ) + 1))
      (Ioo (0 : ℝ) 3) := by
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrp := intervalIntegral.intervalIntegrable_rpow' (r := 1 / (n : ℝ) + 1)
      (by linarith [div_pos zero_lt_one hn_pos']) (a := 0) (b := 3)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hrp
    exact (hrp.mono_set Ioo_subset_Ioc_self).const_mul _
  have hmono_int :
      ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) * (1 - (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2)) ≤
        ∫ r in Ioo (0 : ℝ) 3, ((1 + 1 / (n : ℝ)) / 2) * τ ^ 2 * r ^ (1 / (n : ℝ) + 1) := by
    refine setIntegral_mono_on hI_lhs hI_rhs measurableSet_Ioo fun r hr => ?_
    have hbern := one_sub_one_add_rpow_neg_le (u := τ ^ 2 * r ^ 2) (p := (1 + 1 / (n : ℝ)) / 2)
      (by positivity) (by positivity)
    rw [show -((1 + 1 / (n : ℝ)) / 2) = -(1 + 1 / (n : ℝ)) / 2 by ring] at hbern
    have hpow_r : r ^ (1 / (n : ℝ) - 1) * r ^ 2 = r ^ (1 / (n : ℝ) + 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]
      congr 1; ring
    calc r ^ (1 / (n : ℝ) - 1) * (1 - (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2))
        ≤ r ^ (1 / (n : ℝ) - 1) * (((1 + 1 / (n : ℝ)) / 2) * (τ ^ 2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hr.1.le _)
      _ = ((1 + 1 / (n : ℝ)) / 2) * τ ^ 2 * (r ^ (1 / (n : ℝ) - 1) * r ^ 2) := by ring
      _ = ((1 + 1 / (n : ℝ)) / 2) * τ ^ 2 * r ^ (1 / (n : ℝ) + 1) := by rw [hpow_r]
  have hrhs_eval :
      ∫ r in Ioo (0 : ℝ) 3, ((1 + 1 / (n : ℝ)) / 2) * τ ^ 2 * r ^ (1 / (n : ℝ) + 1) =
        ((1 + 1 / (n : ℝ)) / 2) * τ ^ 2 * ((3 : ℝ) ^ (2 + 1 / (n : ℝ)) / (2 + 1 / (n : ℝ))) := by
    rw [integral_const_mul]
    congr 1
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      integral_rpow (Or.inl (by
        have hpos_n : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        linarith)),
      Real.zero_rpow (by positivity), sub_zero]
    rw [show (1 / (n : ℝ) + 1 + 1 : ℝ) = 2 + 1 / (n : ℝ) by ring]
  have h1n_le : 1 / (n : ℝ) ≤ 1 / 6 := by
    have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hn6
  have h3pow_le : (3 : ℝ) ^ (2 + 1 / (n : ℝ)) ≤ 18 := by
    have h1 : (3 : ℝ) ^ (2 + 1 / (n : ℝ)) ≤ (3 : ℝ) ^ (2 + 1 / 6 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (3 : ℝ) ^ (2 + 1 / 6 : ℝ) = 9 * (3 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [Real.rpow_add (by norm_num), show (3 : ℝ) ^ (2 : ℝ) = 9 by norm_num]
    have h3 : (3 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      calc (3 : ℝ) ^ (1 / 6 : ℝ) ≤ ((2 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hfrac_le : (3 : ℝ) ^ (2 + 1 / (n : ℝ)) / (2 + 1 / (n : ℝ)) ≤ 9 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  calc 2 * ∫ r in Ioo (0 : ℝ) 3, r ^ (1 / (n : ℝ) - 1) *
        (1 - (1 + τ ^ 2 * r ^ 2) ^ (-(1 + 1 / (n : ℝ)) / 2))
      ≤ 2 * (((1 + 1 / (n : ℝ)) / 2) * τ ^ 2 * ((3 : ℝ) ^ (2 + 1 / (n : ℝ)) / (2 + 1 / (n : ℝ)))) := by
        linarith [hmono_int, hrhs_eval]
    _ = (1 + 1 / (n : ℝ)) * ((3 : ℝ) ^ (2 + 1 / (n : ℝ)) / (2 + 1 / (n : ℝ))) * τ ^ 2 := by ring
    _ ≤ (7 / 6 : ℝ) * 9 * τ ^ 2 := by
        have hpos_f : 0 ≤ (3 : ℝ) ^ (2 + 1 / (n : ℝ)) / (2 + 1 / (n : ℝ)) := by positivity
        have h1n_add : 1 + 1 / (n : ℝ) ≤ 7 / 6 := by linarith [h1n_le]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1n_add hfrac_le hpos_f (by norm_num)) (sq_nonneg τ)
    _ ≤ 12 * τ ^ 2 := by nlinarith [sq_nonneg τ]

end CurvH2H2Helpers

open Polynomial MeasureTheory

theorem OMA.solution :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  exact CurvH2H2Helpers.solution_aux
