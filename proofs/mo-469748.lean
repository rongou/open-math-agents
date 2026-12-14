import OMAStatements.S_mo_469748

open OMA.S_mo_469748
open MeasureTheory Set

namespace OMA.P_mo_469748

lemma bw_pos (t : ℝ) : 0 < bandWeight t := by
  unfold bandWeight; have := Real.exp_pos t; positivity

lemma bw_lt_one (t : ℝ) : bandWeight t < 1 := by
  unfold bandWeight
  have := Real.exp_pos t
  rw [inv_eq_one_div, div_lt_one (by linarith)]; linarith

lemma bw_mul_exp (t : ℝ) : bandWeight t * Real.exp t = 1 - bandWeight t := by
  unfold bandWeight; have := Real.exp_pos t; field_simp; ring

lemma bw_zero : bandWeight 0 = 1 / 2 := by unfold bandWeight; norm_num

lemma bw_quarter (t : ℝ) (ht : t ≤ 1) : 1 / 4 ≤ bandWeight t := by
  unfold bandWeight
  have h1 := Real.exp_le_exp.2 ht
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos t
  rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; linarith

lemma gap (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (t - s) / 16 ≤ bandWeight s - bandWeight t := by
  have key : bandWeight s - bandWeight t =
      (Real.exp t - Real.exp s) * (bandWeight s * bandWeight t) := by
    unfold bandWeight; have := Real.exp_pos s; have := Real.exp_pos t; field_simp; ring
  have hexp : t - s ≤ Real.exp t - Real.exp s := by
    have h1 := Real.add_one_le_exp (t - s)
    have h2 : Real.exp t = Real.exp s * Real.exp (t - s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp s := Real.one_le_exp hs
    rw [h2]
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hst),
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le]
  have q1 := bw_quarter s (by linarith)
  have q2 := bw_quarter t ht
  have hb : 1 / 16 ≤ bandWeight s * bandWeight t := by nlinarith
  rw [key]
  nlinarith [mul_le_mul hexp hb (by norm_num) (by linarith)]

lemma part1 (t x : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    bandWeight t * (density 0 x ^ (1 - t) * density 1 x ^ t) =
      (bandWeight 0 ^ (1 - t) * bandWeight 1 ^ t) * density t x := by
  by_cases hl : x ∈ leftBand
  · simp only [density, if_pos hl]; ring
  · by_cases hr : x ∈ rightBand
    · simp only [density, if_neg hl, if_pos hr]
      have e0 : 1 - bandWeight 0 = bandWeight 0 := by rw [bw_zero]; norm_num
      have e1 : 1 - bandWeight 1 = bandWeight 1 * Real.exp 1 := (bw_mul_exp 1).symm
      rw [e0, e1, Real.mul_rpow (bw_pos 1).le (Real.exp_pos 1).le, Real.exp_one_rpow,
        ← bw_mul_exp t]
      ring
    · simp only [density, if_neg hl, if_neg hr]
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring

lemma part2 (t : ℝ) : IsProbabilityMeasure (interpolant t) ∧ interpolant t (Icc 0 3)ᶜ = 0 := by
  have hw := bw_pos t
  have hw1 := bw_lt_one t
  constructor
  · constructor
    simp only [interpolant, Measure.add_apply, Measure.smul_apply,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, leftBand, rightBand,
      Real.volume_Icc, smul_eq_mul]
    norm_num
    rw [← ENNReal.ofReal_add hw.le (by linarith)]
    simp
  · have e1 : (Icc (0:ℝ) 3)ᶜ ∩ leftBand = ∅ := by
      ext x
      simp only [leftBand, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h, a, b⟩
      exact h ⟨a, by linarith⟩
    have e2 : (Icc (0:ℝ) 3)ᶜ ∩ rightBand = ∅ := by
      ext x
      simp only [rightBand, mem_inter_iff, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h, a, b⟩
      exact h ⟨by linarith, b⟩
    simp only [interpolant, Measure.add_apply, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Icc.compl, e1, e2, measure_empty, smul_eq_mul,
      mul_zero, add_zero]

lemma interp_Iic (s : ℝ) : interpolant s (Iic 1) = ENNReal.ofReal (bandWeight s) := by
  have h1 : Iic (1:ℝ) ∩ leftBand = Icc 0 1 := by
    ext x
    simp only [leftBand, mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩
  have h2 : Iic (1:ℝ) ∩ rightBand = ∅ := by
    ext x
    simp only [rightBand, mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨a, b, _⟩
    linarith
  simp only [interpolant, Measure.add_apply, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic, h1, h2, measure_empty, Real.volume_Icc,
    smul_eq_mul]
  simp

lemma interp_Iio (s : ℝ) : interpolant s (Iio 2) = ENNReal.ofReal (bandWeight s) := by
  have h1 : Iio (2:ℝ) ∩ leftBand = Icc 0 1 := by
    ext x
    simp only [leftBand, mem_inter_iff, mem_Iio, mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨by linarith [h.2], h⟩⟩
  have h2 : Iio (2:ℝ) ∩ rightBand = ∅ := by
    ext x
    simp only [rightBand, mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨a, b, _⟩
    linarith
  simp only [interpolant, Measure.add_apply, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iio, h1, h2, measure_empty, Real.volume_Icc,
    smul_eq_mul]
  simp

lemma part3 (s t : ℝ) :
    ENNReal.ofReal (bandWeight s - bandWeight t) ≤
      transportSq (interpolant s) (interpolant t) := by
  unfold transportSq
  apply le_sInf
  rintro c ⟨π, h1, h2, rfl⟩
  have hA : interpolant s (Iic 1) = π (Prod.fst ⁻¹' Iic 1) := by
    rw [← h1, Measure.map_apply measurable_fst measurableSet_Iic]
  have hB : interpolant t (Iio 2) = π (Prod.snd ⁻¹' Iio 2) := by
    rw [← h2, Measure.map_apply measurable_snd measurableSet_Iio]
  have hsub : Prod.fst ⁻¹' Iic (1:ℝ) ⊆
      (Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ)) ∪ Prod.snd ⁻¹' Iio 2 := by
    intro z hz
    by_cases h : z.2 < 2
    · exact Or.inr h
    · exact Or.inl ⟨hz, not_lt.1 h⟩
  have key : ENNReal.ofReal (bandWeight s) ≤
      π (Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ)) + ENNReal.ofReal (bandWeight t) :=
    calc ENNReal.ofReal (bandWeight s) = interpolant s (Iic 1) := (interp_Iic s).symm
      _ = π (Prod.fst ⁻¹' Iic 1) := hA
      _ ≤ π ((Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ)) ∪ Prod.snd ⁻¹' Iio 2) :=
          measure_mono hsub
      _ ≤ π (Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ)) + π (Prod.snd ⁻¹' Iio 2) :=
          measure_union_le _ _
      _ = π (Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ)) + ENNReal.ofReal (bandWeight t) := by
          rw [← hB, interp_Iio]
  have hmeas : Measurable fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 - z.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).pow_const 2)
  have hcost : π (Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ)) ≤
      ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
    calc π (Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ))
        = ∫⁻ _ in Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ), 1 ∂π := by
          rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ z in Prod.fst ⁻¹' Iic (1:ℝ) ∩ Prod.snd ⁻¹' Ici (2:ℝ),
            ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
          apply setLIntegral_mono hmeas
          intro z hz
          have ha : z.1 ≤ 1 := hz.1
          have hb : 2 ≤ z.2 := hz.2
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg (z.2 - z.1 - 1)]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [ENNReal.ofReal_sub _ (bw_pos t).le, tsub_le_iff_right]
  exact key.trans (by gcongr)

lemma part4 : ¬ ∃ m : ℝ → ℝ, IntervalIntegrable m volume 0 1 ∧
    ∀ s t, 0 < s → s < t → t < 1 →
      0 ≤ (∫ u in s..t, m u) ∧
      transportSq (interpolant s) (interpolant t) ≤
        ENNReal.ofReal ((∫ u in s..t, m u) ^ 2) := by
  rintro ⟨m, hm, H⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * ∫ u in (1/4:ℝ)..(1/2), m u)
  set N : ℕ := n + 1 with hNdef
  have hN1 : (1:ℝ) ≤ N := by
    rw [hNdef]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hnN : (n:ℝ) < N := by rw [hNdef]; push_cast; linarith
  have hN0 : (N:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hNsq : (0:ℝ) < 4 * (N:ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos (by linarith) 2)
  set a : ℕ → ℝ := fun k => 1 / 4 + (k:ℝ) / (4 * (N:ℝ) ^ 2) with ha
  have ha_mem : ∀ k, k ≤ N ^ 2 → 1 / 4 ≤ a k ∧ a k ≤ 1 / 2 := by
    intro k hk
    have hk' : (k:ℝ) ≤ (N:ℝ) ^ 2 := by exact_mod_cast hk
    simp only [ha]
    constructor
    · have : 0 ≤ (k:ℝ) / (4 * (N:ℝ) ^ 2) := div_nonneg (Nat.cast_nonneg k) hNsq.le
      linarith
    · have : (k:ℝ) / (4 * (N:ℝ) ^ 2) ≤ 1 / 4 := by rw [div_le_iff₀ hNsq]; linarith
      linarith
  have hc : 0 < 1 / (8 * (N:ℝ)) := div_pos one_pos (by linarith)
  have hdiff : ∀ k, a (k + 1) - a k = 16 * (1 / (8 * (N:ℝ))) ^ 2 := by
    intro k; simp only [ha]; push_cast; field_simp; ring
  have hint : ∀ k < N ^ 2, IntervalIntegrable m volume (a k) (a (k + 1)) := by
    intro k hk
    have h1 := ha_mem k hk.le
    have h2 := ha_mem (k + 1) hk
    apply hm.mono_set
    apply Set.uIcc_subset_uIcc
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hbound : ∀ k ∈ Finset.range (N ^ 2), 1 / (8 * (N:ℝ)) ≤ ∫ u in a k..a (k + 1), m u := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 := ha_mem k hk.le
    have h2 := ha_mem (k + 1) hk
    have hd := hdiff k
    have hpos := pow_pos hc 2
    have hlt : a k < a (k + 1) := by linarith
    obtain ⟨h0, hT⟩ := H (a k) (a (k + 1)) (by linarith) hlt (by linarith)
    have h3 := (part3 (a k) (a (k + 1))).trans hT
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h3
    have h4 := (gap (a k) (a (k + 1)) (by linarith) hlt.le (by linarith)).trans h3
    rw [hd] at h4
    nlinarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hfin := (Finset.sum_le_sum hbound).trans_eq hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfin
  have ha0 : a 0 = 1 / 4 := by simp [ha]
  have haN : a (N ^ 2) = 1 / 2 := by simp only [ha]; push_cast; field_simp; ring
  rw [ha0, haN] at hfin
  have hc2 : ((N ^ 2 : ℕ) : ℝ) * (1 / (8 * (N:ℝ))) = (N:ℝ) / 8 := by
    push_cast; field_simp
  linarith

end OMA.P_mo_469748

theorem OMA.solution : type_of% @OMA.S_mo_469748.main :=
  ⟨OMA.P_mo_469748.part1, OMA.P_mo_469748.part2,
    fun s t _ => OMA.P_mo_469748.part3 s t, OMA.P_mo_469748.part4⟩
