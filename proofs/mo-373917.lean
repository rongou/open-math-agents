import OMAStatements.S_mo_373917

open OMA.S_mo_373917
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace OMA.P_mo_373917

lemma gaussian_bound :
    (gaussianReal 0 (1 / 256)).real (Icc (-1/16 : ℝ) (-1/64)) ≥ 3/32 := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num)]
  have hpos : 0 ≤ ∫ x in Icc (-1/16 : ℝ) (-1/64), gaussianPDFReal 0 (1/256) x :=
    integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _
  rw [ENNReal.toReal_ofReal hpos]
  have hb : ∀ x ∈ Icc (-1/16 : ℝ) (-1/64), (2 : ℝ) ≤ gaussianPDFReal 0 (1/256) x := by
    intro x hx
    rw [gaussianPDFReal_def]
    have hpi := Real.pi_lt_four
    have hs : Real.sqrt (2 * Real.pi * ((1/256 : ℝ≥0) : ℝ)) ≤ 1/4 := by
      apply (Real.sqrt_le_iff).2
      norm_num
      linarith
    have hspos : 0 < Real.sqrt (2 * Real.pi * ((1/256 : ℝ≥0) : ℝ)) := by positivity
    have hi : (4 : ℝ) ≤ (Real.sqrt (2 * Real.pi * ((1/256 : ℝ≥0) : ℝ)))⁻¹ := by
      apply (le_inv_comm₀ (by norm_num) hspos).2
      simpa only [show (4 : ℝ)⁻¹ = 1/4 by norm_num] using hs
    have hx1 := hx.1
    have hx2 := hx.2
    have hx3 : x^2 ≤ 1/256 := by nlinarith [mul_nonneg (show 0 ≤ x + 1/16 by linarith) (show 0 ≤ 1/16 - x by linarith)]
    have he : (1/2 : ℝ) ≤ Real.exp (-(x - 0)^2 / (2 * ((1/256 : ℝ≥0) : ℝ))) := by
      norm_num
      apply le_trans _ (Real.add_one_le_exp (-(x^2) / (1/128)))
      linarith
    calc
      2 = 4 * (1/2 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul hi he (by norm_num) (by positivity)
  have hle := integral_mono_ae
    (integrable_const (μ := volume.restrict (Icc (-1/16 : ℝ) (-1/64))) (2 : ℝ))
    (integrable_gaussianPDFReal 0 (1/256)).restrict
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hb))
  apply le_trans _ hle
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num [smul_eq_mul]

lemma truncate_inf (A B : Set ℝ≥0∞) (c : ℝ≥0∞) (hc : c ∈ B)
    (he : ∀ a < c, a ∈ A ↔ a ∈ B) :
    sInf B = min (sInf A) c := by
  have hbc : sInf B ≤ c := sInf_le hc
  apply le_antisymm
  · apply le_min _ hbc
    apply le_sInf
    intro a ha
    by_cases h : a < c
    · exact sInf_le ((he a h).1 ha)
    · exact hbc.trans (le_of_not_gt h)
  · apply le_sInf
    intro b hb
    by_cases h : b < c
    · exact (min_le_left _ _).trans (sInf_le ((he b h).2 hb))
    · exact (min_le_right _ _).trans (le_of_not_gt h)

end OMA.P_mo_373917

open OMA.P_mo_373917

theorem OMA.solution : type_of% @OMA.S_mo_373917.main := by
  classical
  intro Ω m P hP W Y hW hY hEq
  let c : ℝ≥0 := 1/256
  have hc : extinctionTime P Y ≤ (c : ℝ≥0∞) := by
    by_contra! h
    obtain ⟨hp, hE⟩ := hEq c h
    let S := {ω | (c : ℝ≥0∞) < hitTime Y ω}
    let p := (P S).toReal
    have hp0 : 0 < p := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
    have hp1 : p ≤ 1 := by
      simpa [p] using (ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (prob_le_one (μ := P) (s := S)))
    have hlog := Real.log_le_sub_one_of_pos hp0
    have hthreshold : ∀ᵐ ω ∂P, ω ∈ S → -(1/128 : ℝ) - (1/2)*Real.log p ≤ W c ω := by
      filter_upwards [hE] with ω hω hw
      have hy : 0 < Y c ω := by
        by_contra! hn
        change (c : ℝ≥0∞) < hitTime Y ω at hw
        unfold hitTime at hw
        exact (not_le_of_gt hw) (sInf_le ⟨c, rfl, hn⟩)
      have hmin : min 1 (max 0 (Y c ω + 1)) = 1 := by
        apply min_eq_left
        exact (show 1 ≤ Y c ω + 1 by linarith).trans (le_max_right _ _)
      rw [hmin] at hω
      change Y c ω = 1/256 + (c : ℝ) + W c ω + (1/2 : ℝ) * 1 * Real.log p at hω
      norm_num [c] at hω
      linarith
    have hLaw := hW.toIsPreBrownianReal.hasLaw_eval c
    have ht := measure_mono_ae hthreshold
    have hpt : p ≤ P.real {ω | -(1/128 : ℝ) - (1/2)*Real.log p ≤ W c ω} :=
      ENNReal.toReal_mono (measure_ne_top _ _) ht
    have hm := mgf_gaussianReal hLaw.map_eq 4
    have hint : Integrable (fun ω => Real.exp (4 * W c ω)) P := by
      rw [← mgf_pos_iff, hm]
      positivity
    have hh := hpt.trans (measure_ge_le_exp_mul_mgf _ (by norm_num : (0:ℝ) ≤ 4) hint)
    rw [hm, ← Real.exp_add, ← Real.exp_log hp0] at hh
    rw [Real.exp_le_exp] at hh
    norm_num [c] at hh
    have hlarge : 15/16 ≤ p := by linarith
    let I := Icc (-1/16 : ℝ) (-1/64)
    have hI : P.real {ω | W c ω ∈ I} = (gaussianReal 0 c).real I :=
      hLaw.measureReal_eq (p := fun x => x ∈ I) measurableSet_Icc
    have hsmall : p ≤ 1 - 3/32 := by
      have hdis : ∀ᵐ ω ∂P, ω ∈ S → ω ∈ {ω | W c ω ∈ I}ᶜ := by
        filter_upwards [hthreshold] with ω hω hs hi
        have hi' : W c ω ≤ -1/64 := hi.2
        linarith [hω hs]
      have hpcomp := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hdis)
      have hmeas : NullMeasurableSet {ω | W c ω ∈ I} P :=
        hLaw.aemeasurable.nullMeasurable measurableSet_Icc
      change p ≤ P.real {ω | W c ω ∈ I}ᶜ at hpcomp
      rw [measureReal_compl₀ hmeas, probReal_univ, hI] at hpcomp
      exact hpcomp.trans (by have := gaussian_bound; change 3/32 ≤ (gaussianReal 0 c).real I at this; linarith)
    linarith
  refine ⟨hc, ?_⟩
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => if t < c then Y t ω else 0
  have hZ : ∀ t < c, Z t = Y t := by intro t ht; funext ω; simp [Z, ht]
  have hit : hitTime Z = fun ω => min (hitTime Y ω) (c : ℝ≥0∞) := by
    funext ω
    apply truncate_inf
    · exact ⟨c, rfl, by simp [Z]⟩
    · intro a ha
      constructor <;> rintro ⟨t, rfl, ht⟩ <;> exact ⟨t, rfl, by
        have htc : t < c := by exact_mod_cast ha
        simpa [Z, htc] using ht⟩
  have hext : extinctionTime P Z = extinctionTime P Y := by
    apply (truncate_inf _ _ (c : ℝ≥0∞) ?_ ?_).trans (min_eq_left hc)
    · refine ⟨c, rfl, ?_⟩
      have he : {ω | sInf ((fun r => Z r ω) '' Iic c) ≤ 0} = univ := by
        ext ω
        simp only [mem_setOf_eq, mem_univ, iff_true]
        by_cases hb : BddBelow ((fun r => Z r ω) '' Iic c)
        · apply csInf_le hb
          exact ⟨c, by simp, by simp [Z]⟩
        · rw [Real.sInf_of_not_bddBelow hb]
      rw [he, measure_univ]
    · intro a ha
      constructor <;> rintro ⟨t, rfl, ht⟩ <;> refine ⟨t, rfl, ?_⟩
      all_goals
        have htc : t < c := by exact_mod_cast ha
        have he : ∀ ω, (fun r => Z r ω) '' Iic t = (fun r => Y r ω) '' Iic t := by
          intro ω
          apply image_congr
          intro r hr
          rw [hZ r (lt_of_le_of_lt hr htc)]
        simpa only [he] using ht
  refine ⟨Z, ?_, ?_, hext, ?_, ?_, ?_⟩
  · rw [hit]
    fun_prop
  · intro t ht
    rw [hext] at ht
    have htc : t < c := by exact_mod_cast ht.trans_le hc
    have hs : {ω | (t : ℝ≥0∞) < hitTime Z ω} = {ω | (t : ℝ≥0∞) < hitTime Y ω} := by
      ext ω
      simp [hit, lt_min_iff, ht.trans_le hc]
    rw [hs, hZ t htc]
    exact hEq t ht
  · intro t ht
    exact hZ t (by exact_mod_cast ht.trans_le hc)
  · have he : {ω | hitTime Z ω = ⊤} = ∅ := by
      ext ω
      simp [hit, min_eq_top]
    rw [he, measure_empty]
  · have he : {ω | ∀ t, 0 < Z t ω} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro h
      simpa [Z] using h c
    rw [he, measure_empty]
