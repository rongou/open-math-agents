import OMAStatements.S_mo_186083
import Mathlib

namespace OMA.W236

noncomputable def spk (ε x : ℝ) : ℝ := 2 * max 0 (1 - |x| / ε)
noncomputable def plt (x : ℝ) : ℝ := max 0 (min 1 (min (x - 4) (16 - x)))

lemma spk_cont (ε : ℝ) : Continuous (spk ε) := by unfold spk; fun_prop
lemma plt_cont : Continuous plt := by unfold plt; fun_prop
lemma spk_nonneg (ε x : ℝ) : 0 ≤ spk ε x := by unfold spk; positivity
lemma plt_nonneg (x : ℝ) : 0 ≤ plt x := by unfold plt; positivity
lemma spk_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) : spk ε x ≤ 2 := by
  unfold spk
  have : 0 ≤ |x| / ε := by positivity
  have : max 0 (1 - |x| / ε) ≤ 1 := max_le (by norm_num) (by linarith)
  linarith
lemma spk_lt {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ≠ 0) : spk ε x < 2 := by
  unfold spk
  have : 0 < |x| / ε := by positivity
  have : max 0 (1 - |x| / ε) < 1 := max_lt (by norm_num) (by linarith)
  linarith
lemma spk_zero {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : ε ≤ |x|) : spk ε x = 0 := by
  unfold spk
  have : 1 ≤ |x| / ε := by rw [le_div_iff₀ hε]; linarith
  have : max 0 (1 - |x| / ε) = 0 := max_eq_left (by linarith)
  rw [this]; ring
lemma spk_at_zero (ε : ℝ) : spk ε 0 = 2 := by unfold spk; simp
lemma plt_le (x : ℝ) : plt x ≤ 1 := by
  unfold plt; exact max_le (by norm_num) (min_le_left _ _)
lemma plt_low {x : ℝ} (hx : x ≤ 4) : plt x = 0 := by
  unfold plt
  apply max_eq_left
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
lemma plt_mid {x : ℝ} (h1 : 5 ≤ x) (h2 : x ≤ 15) : plt x = 1 := by
  unfold plt
  rw [min_eq_left (le_min (by linarith) (by linarith))]
  norm_num

end OMA.W236

open MeasureTheory Set OMA.W236 in
theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ h0 hsupp hint
  have hc : Continuous φ := hφ.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  set K : ℝ := max C 1 with hKdef
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : ∀ y, φ y ≤ K := by
    intro y
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · have := hC y hy
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    · rw [hsupp y hy]; exact hKpos.le
  set ε : ℝ := 1 / (8 * K) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 8 := by
    rw [hεdef]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have : (1 : ℝ) ≤ K := le_max_right _ _
    linarith
  set f : ℝ → ℝ := fun x => spk ε x + plt x with hf
  have fcont : Continuous f := (spk_cont ε).add plt_cont
  have hval : ∀ u : ℝ, 6 ≤ u → u ≤ 7 → OMA.S_mo_186083.mollify φ f u = 1 := by
    intro u h1 h2
    unfold OMA.S_mo_186083.mollify
    refine (intervalIntegral.integral_congr ?_).trans hint
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [hf]
    rw [spk_zero hε, plt_mid (by linarith) (by linarith)]
    · ring
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hbound : ∀ x, OMA.S_mo_186083.mollify φ f x ≤ 1 := by
    intro x
    unfold OMA.S_mo_186083.mollify
    by_cases hx : |x| ≤ 2
    · have hx' := abs_le.1 hx
      have e1 : (∫ y in (-1 : ℝ)..1, φ y * f (x - y)) = ∫ y in (-1 : ℝ)..1, φ y * spk ε (x - y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num)] at hy
        obtain ⟨hy1, hy2⟩ := hy
        simp only [hf]
        rw [plt_low (by linarith)]; ring
      rw [e1, intervalIntegral.integral_of_le (by norm_num)]
      have hcont2 : Continuous (fun y => φ y * spk ε (x - y)) :=
        hc.mul ((spk_cont ε).comp (continuous_const.sub continuous_id))
      have hint1 : IntegrableOn (fun y => φ y * spk ε (x - y)) (Ioc (-1 : ℝ) 1) :=
        (hcont2.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hgi : Integrable ((Icc (x - ε) (x + ε)).indicator (fun _ => 2 * K)) :=
        (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
      calc (∫ y in Ioc (-1 : ℝ) 1, φ y * spk ε (x - y))
          ≤ ∫ y in Ioc (-1 : ℝ) 1, (Icc (x - ε) (x + ε)).indicator (fun _ => 2 * K) y := by
            apply setIntegral_mono_on hint1 hgi.integrableOn measurableSet_Ioc
            intro y _
            by_cases hy : y ∈ Icc (x - ε) (x + ε)
            · rw [indicator_of_mem hy]
              have := hK y
              have := spk_le hε (x - y)
              have := spk_nonneg ε (x - y)
              have := h0 y
              nlinarith
            · rw [indicator_of_notMem hy, spk_zero hε]
              · simp
              · simp only [mem_Icc, not_and_or, not_le] at hy
                rcases hy with hy | hy
                · rw [abs_of_nonneg (by linarith)]; linarith
                · rw [abs_of_neg (by linarith)]; linarith
        _ ≤ ∫ y, (Icc (x - ε) (x + ε)).indicator (fun _ => 2 * K) y := by
            apply setIntegral_le_integral hgi
            exact Filter.Eventually.of_forall (fun y => indicator_nonneg
              (fun _ _ => by positivity) y)
        _ = 1 / 2 := by
            rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul, hεdef]
            field_simp
            ring
        _ ≤ 1 := by norm_num
    · replace hx := not_le.1 hx
      refine le_trans ?_ hint.le
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact (hc.mul (fcont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      · exact hc.intervalIntegrable _ _
      · intro y hy
        obtain ⟨hy1, hy2⟩ := hy
        simp only [hf]
        have hxy : ε ≤ |x - y| := by
          have : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
          have : |y| ≤ 1 := abs_le.2 ⟨hy1, hy2⟩
          linarith
        rw [spk_zero hε hxy]
        have := plt_le (x - y)
        have := h0 y
        nlinarith
  refine ⟨f, fcont, fun x => add_nonneg (spk_nonneg _ _) (plt_nonneg _), ?_, 6, 7, by norm_num,
    ?_, ?_⟩
  · intro x hx
    simp only [hf]
    rw [spk_at_zero, plt_low (x := 0) (by norm_num)]
    by_cases hxe : |x| < ε
    · rw [plt_low (by linarith [(abs_lt.1 hxe).2])]
      have := spk_lt hε hx
      linarith
    · replace hxe := not_lt.1 hxe
      rw [spk_zero hε hxe]
      have := plt_le x
      linarith
  · intro x; rw [hval 6 (by norm_num) (by norm_num)]; exact hbound x
  · intro x; rw [hval 7 (by norm_num) (by norm_num)]; exact hbound x
