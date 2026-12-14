import OMAStatements.S_mo_332926
import Mathlib

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

private lemma mass_formula {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K]
    (μ ν : Measure K) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Finset K) (hs : μ (↑S : Set K)ᶜ = 0) (hp : ∀ x ∈ S, 0 < ν {x}) :
    klDiv μ ν = ENNReal.ofReal (∑ x ∈ S, μ.real {x} * (Real.log (μ.real {x}) - Real.log (ν.real {x}))) := by
  classical
  have hr := Measure.restrict_eq_self_of_ae_mem (s := (↑S : Set K)) (μ := μ) (ae_iff.mpr hs)
  have hac : μ ≪ ν := by
    intro t ht
    apply measure_mono_null _ hs
    intro x hx hxs
    exact (hp x hxs).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hx) ht)
  have hi : IntegrableOn (llr μ ν) (↑S : Set K) μ := by
    clear hr hac hp hs
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, ← Set.singleton_union]
      apply IntegrableOn.union _ ih
      apply integrableOn_singleton <;> finiteness
  have hi' := hi
  rw [IntegrableOn, hr] at hi'
  rw [klDiv_of_ac_of_integrable hac hi']
  simp only [Measure.real, measure_univ, add_sub_cancel_right]
  congr 1
  calc
    _ = ∫ x in (↑S : Set K), llr μ ν x ∂μ := by rw [hr]
    _ = _ := integral_finset S hi
    _ = _ := ?_
  apply Finset.sum_congr rfl
  intro x hx
  have h := Measure.setLIntegral_rnDeriv hac {x}
  rw [lintegral_singleton] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at he
  have hn : ν.real {x} ≠ 0 := (ENNReal.toReal_pos (hp x hx).ne' (measure_ne_top _ _)).ne'
  simp only [smul_eq_mul, llr]
  by_cases hz : μ.real {x} = 0
  · simp [hz]
    aesop
  · change (μ.rnDeriv ν x).toReal * ν.real {x} = μ.real {x} at he
    rw [(eq_div_iff hn).mpr he, Real.log_div hz hn]
    aesop

theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  intro K _ _ _ _ _ μ ν S hs hp νs hlim
  classical
  have ht (x) (hx : x ∈ S) : Tendsto (fun n => νs n {x}) atTop (𝓝 (ν {x})) := by
    apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hlim
    rw [(show IsClopen ({x} : Set K) from ⟨isClosed_singleton, (hp x hx).1⟩).frontier_eq]
    simp
  have he : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < νs n {x} := by
    rw [Filter.eventually_all_finset]
    intro x hx
    exact (ht x hx).eventually_const_lt (hp x hx).2
  have pos (p : ProbabilityMeasure K) (x : K) (h : 0 < p {x}) : 0 < (p : Measure K) {x} := by
    change 0 < ((p : Measure K) {x}).toNNReal at h
    exact (ENNReal.toNNReal_pos_iff.mp h).1
  rw [mass_formula _ _ S hs (fun x hx => pos _ _ (hp x hx).2)]
  apply Tendsto.congr' (f₁ := fun n => ENNReal.ofReal (∑ x ∈ S, (μ : Measure K).real {x} * (Real.log ((μ : Measure K).real {x}) - Real.log ((νs n : Measure K).real {x})) ))
  · filter_upwards [he] with n hn
    exact (mass_formula _ _ S hs (fun x hx => pos _ _ (hn x hx))).symm
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply tendsto_finset_sum
  intro x hx
  apply tendsto_const_nhds.mul
  apply tendsto_const_nhds.sub
  apply (Real.continuousAt_log ((ENNReal.toReal_pos (pos _ _ (hp x hx).2).ne' (measure_ne_top _ _)).ne')).tendsto.comp
  exact NNReal.continuous_coe.continuousAt.tendsto.comp (ht x hx)
