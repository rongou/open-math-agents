import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2
import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Complex Filter Set NumberField Asymptotics
open scoped NumberField Topology

namespace LocalCoefficients

-- The convergence-half-plane lemmas use the ideal-counting argument of
-- DedekindMellin (merged ERH R1.H1.R1.H1), from the Dedekind zeta residue formula.
noncomputable abbrev idealCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem countMean (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, idealCount]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem seriesSummable (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
    (r := 1) (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using countMean K))
    (fun n => Nat.cast_nonneg _) zero_le_one hs
  simpa only [ofReal_natCast] using h

theorem analyticZeta (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (dedekindZeta K) s := by
  have h : LSeries.abscissaOfAbsConv (fun n => (idealCount K n : ℂ)) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun x hx => seriesSummable K (s := x) hx)
  exact LSeries_analyticOnNhd _ s (h.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

theorem zeta_two_ne_zero (K : Type*) [Field K] [NumberField K] : dedekindZeta K 2 ≠ 0 := by
  let c := fun n => (idealCount K n : ℂ)
  have summ : Summable (LSeries.term c 2) := seriesSummable K (by norm_num)
  have termRe (n : ℕ) : (LSeries.term c 2 n).re = (idealCount K n : ℝ) / (n:ℝ)^2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn]
      norm_cast
      rw [show (c n / ↑(n^2) : ℂ) = (((idealCount K n:ℝ) / ↑(n^2) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have oneTerm : 0 < (LSeries.term c 2 1).re := by
    rw [termRe]
    have countOne : idealCount K 1 = 1 := by simp [idealCount, Ideal.absNorm_eq_one_iff]
    norm_num [countOne]
  have sumpos : 0 < (∑' n, LSeries.term c 2 n).re := by
    rw [Complex.re_tsum summ]
    refine (Complex.hasSum_re summ.hasSum).summable.tsum_pos ?_ 1 oneTerm
    intro n
    rw [termRe]
    positivity
  change (∑' n, LSeries.term c 2 n) ≠ 0
  exact ne_of_apply_ne Complex.re (by simpa only [zero_re] using sumpos.ne')

theorem reciprocal_coefficients (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) (h0 : F 0 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (iteratedDeriv k F 0 / k.factorial) *
      (iteratedDeriv (n-k) (fun w => (F w)⁻¹) 0 / (n-k).factorial) =
      if n=0 then 1 else 0 := by
  let G := fun w => (F w)⁻¹
  have hG : AnalyticAt ℂ G 0 := hF.inv h0
  have hfg : F*G =ᶠ[𝓝 0] fun _ : ℂ => 1 := by
    filter_upwards [hF.continuousAt.eventually_ne h0] with w hw
    exact mul_inv_cancel₀ hw
  have ider := hfg.iteratedDeriv_eq (n := n)
  have hmul := iteratedDeriv_mul (n := n) hF.contDiffAt hG.contDiffAt
  have hfact : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  calc _ = (∑ k ∈ Finset.range (n+1), (n.choose k:ℂ)*iteratedDeriv k F 0*
                iteratedDeriv (n-k) G 0)/n.factorial := by
         rw [Finset.sum_div]
         apply Finset.sum_congr rfl
         intro k hk
         rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
         dsimp [G]
         field_simp
       _ = iteratedDeriv n (fun _ : ℂ => 1) 0 / n.factorial := by rw [← hmul, ider]
       _ = _ := by rw [iteratedDeriv_const]; cases n <;> simp

theorem arithmetic_recurrence (K : Type) [Field K] [NumberField K] (n : ℕ) :
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d*((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    let b := fun j : ℕ => iteratedDeriv j (fun w => (F w)⁻¹) 0 / j.factorial
    ∑ k ∈ Finset.range (n+1), a k * b (n-k) = if n=0 then 1 else 0 := by
  intro T d F a b
  have hT : AnalyticAt ℂ T 0 := (analyticAt_const.add analyticAt_id).div
    (analyticAt_const.sub analyticAt_id) (by simp)
  have ht0 : T 0 = 2 := by simp [T]
  have hZ := (analyticZeta K (s := T 0) (by rw [ht0]; norm_num)).comp hT
  have hF : AnalyticAt ℂ F 0 :=
    ((analyticAt_const.sub analyticAt_id).pow _).mul ((hT.sub analyticAt_const).mul hZ)
  have hn : F 0 ≠ 0 := by norm_num [F, ht0, zeta_two_ne_zero K]
  exact reciprocal_coefficients F hF hn n

end LocalCoefficients

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2.H1 := LocalCoefficients.arithmetic_recurrence
