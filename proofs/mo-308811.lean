import OMAStatements.S_mo_308811

-- Credit: @Aranduil
-- Explicit finite realization of the interval proposed by fedja in MO comment 771117.
namespace OMA.ErgodicCounter

open MeasureTheory ProbabilityTheory Set OMA.S_mo_308811

private def pulse : Finset (Fin 16) := Finset.univ.filter fun w => w.val < 5
private def hits : Finset (Fin 16) := {4, 5, 10, 11, 12, 13}
private def signal (w : Fin 16) : ℕ := if w ∈ pulse then 1 else 0
private def step (w : Fin 16) : Fin 16 := w + 1
private def scale (w : Fin 16) : ℕ := if w.val < 10 then 2 else 1

private theorem numeric : ∀ w : Fin 16, w ∈ hits →
    2 ^ scale w ≤ ∑ i ∈ Finset.Ico (3 * 2 ^ scale w) (4 * 2 ^ scale w), signal (step^[i] w) := by
  decide

private noncomputable def prob : Measure (Fin 16) := uniformOn univ

private theorem prob_finset (s : Finset (Fin 16)) : prob (s : Set (Fin 16)) = s.card / 16 := by
  rw [prob, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin]
  norm_num

private theorem invariant : MeasurePreserving step prob prob := by
  refine ⟨measurable_of_countable _, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) hs, prob, uniformOn_univ, uniformOn_univ,
    Measure.count_apply ((measurable_of_countable step) hs), Measure.count_apply hs]
  have bij : Function.Bijective step := (Equiv.addRight (1 : Fin 16)).bijective
  rw [Set.encard_preimage_of_bijective bij]

private theorem exceed (e : ℕ) {w : Fin 16} (hw : w ∈ hits) :
    ENNReal.ofReal (20/21) < maxFun e 2 step (fun w => (signal w : ℝ)) w := by
  let n := scale w
  have hn : 1 ≤ n := by dsimp [n, scale]; split <;> decide
  have num : 2^n ≤ ∑ i ∈ Finset.Ico (3*2^n) (4*2^n+e), signal (step^[i] w) := by
    refine (numeric w hw).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by simp))
    exact Finset.Ico_subset_Ico le_rfl (Nat.le_add_right _ _)
  have realnum : (2:ℝ)^n ≤ ∑ i ∈ Finset.Ico (3*2^n) (4*2^n+e), (signal (step^[i] w) : ℝ) := by
    exact_mod_cast num
  have av : (1:ℝ) ≤ |∑ i ∈ Finset.Ico (3*2^n) (4*2^n+e), (signal (step^[i] w) : ℝ)| / 2^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using realnum.trans (le_abs_self _)
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num) |>.trans_le
  apply (ENNReal.ofReal_le_ofReal av).trans
  exact le_iSup_of_le n (le_iSup_of_le hn le_rfl)

private theorem bound (e : ℕ) (h : MET e) : False := by
  let _ : IsProbabilityMeasure prob := inferInstanceAs (IsProbabilityMeasure (uniformOn (univ : Set (Fin 16))))
  have integrable : Integrable (fun w => (signal w : ℝ)) prob := by
    simpa [signal, Set.indicator, Finset.mem_coe] using
      (integrable_const (μ := prob) (1:ℝ)).indicator ((pulse : Set (Fin 16)).toFinite.measurableSet)
  have met := h (Fin 16) prob step invariant 2 (by decide) _ integrable (20/21) (by norm_num)
  have rhs : (∫⁻ u in Ioi (1:ℝ), prob {w | 20/21*u/2 < |(signal w : ℝ)|}) =
      prob (pulse : Set (Fin 16)) * ENNReal.ofReal (11/10) := by
    calc
      _ = ∫⁻ u in Ioi (1:ℝ), (Iio (21/10:ℝ)).indicator (fun _ => prob (pulse : Set (Fin 16))) u := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro u hu
        have hu' : 1 < u := hu
        by_cases small : u < 21/10
        · rw [indicator_of_mem (show u ∈ Iio (21/10 : ℝ) from small)]
          dsimp only
          congr 1
          ext w
          by_cases hw : w ∈ pulse <;> simp [signal, hw] <;> linarith
        · rw [indicator_of_notMem (show u ∉ Iio (21/10 : ℝ) from small)]
          dsimp only
          have empty : {w : Fin 16 | 20/21*u/2 < |(signal w : ℝ)|} = ∅ := by
            ext w
            by_cases hw : w ∈ pulse <;> simp [signal, hw] <;> linarith
          rw [empty, measure_empty]
      _ = _ := by
        rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Iio_inter_Ioi, Real.volume_Ioo]
        norm_num
  have lhs := measure_mono (μ := prob) (show (hits : Set (Fin 16)) ⊆ _ from fun _ hw => exceed e hw)
  have contra := lhs.trans met
  rw [rhs, prob_finset, prob_finset, (by decide : hits.card = 6), (by decide : pulse.card = 5)] at contra
  have realContra := ENNReal.toReal_mono (by finiteness) contra
  norm_num [ENNReal.toReal_div, ENNReal.toReal_mul] at realContra

end OMA.ErgodicCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h | h) <;> exact OMA.ErgodicCounter.bound _ h
