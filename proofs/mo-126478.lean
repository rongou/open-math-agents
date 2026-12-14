import OMAStatements.S_mo_126478

open OMA.S_mo_126478 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_126478.main := by
  intro Ω _ P _ σ X x0 t w hσ ht hn hx he hw hwp hm hme hwi
  let a := (σ x0)^2
  have ha : 0 < a := by dsimp [a]; positivity
  have path (ω : Ω) :
      0 ≤ t / timeEnergy σ X t ω ∧
      t / timeEnergy σ X t ω ≤ 2/a + (4*t/a^2) * timeWeight w t ω := by
    let W := timeWeight w t ω
    have hW : 0 ≤ W := intervalIntegral.integral_nonneg ht.le (hwp ω)
    let D := a + 2*t*W
    have hD : 0 < D := by dsimp [D]; positivity
    let h := a*t/D
    have hh : 0 < h := by dsimp [h]; positivity
    have hht : h ≤ t := by
      dsimp [h]
      apply (div_le_iff₀ hD).2
      dsimp [D]
      nlinarith [mul_nonneg (sq_nonneg t) hW]
    have hhW : h*W ≤ a/2 := by
      dsimp [h]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hD).2
      dsimp [D]
      nlinarith [sq_nonneg a]
    have hs : Set.uIcc (0:ℝ) h ⊆ Set.uIcc 0 t := by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le ht.le]
      exact Set.Icc_subset_Icc le_rfl hht
    have heh := (he ω).mono_set hs
    have hwh := (hw ω).mono_set hs
    have hEbound :
        (∫ s in (0:ℝ)..h, (σ (X s ω))^2) ≤ timeEnergy σ X t ω := by
      exact intervalIntegral.integral_mono_interval le_rfl hh.le hht
        (Filter.Eventually.of_forall (fun s => sq_nonneg (σ (X s ω)))) (he ω)
    have hWbound : (∫ s in (0:ℝ)..h, w s ω) ≤ W := by
      apply intervalIntegral.integral_mono_interval le_rfl hh.le hht _ (hw ω)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc 0 t)
        measurableSet_Ioc] with s hs
      exact hwp ω s ⟨hs.1.le, hs.2⟩
    have hlower := intervalIntegral.integral_mono_on hh.le
      (intervalIntegrable_const.sub (hwh.const_mul (h^2))) heh
      (fun s hs => show a - h^2 * w s ω ≤ (σ (X s ω))^2 from by
        have hs' : s ∈ Set.Icc (0:ℝ) t := ⟨hs.1, hs.2.trans hht⟩
        have hb := (abs_le.mp (hm ω s hs')).1
        have hsq : s^2 ≤ h^2 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
        have hmul := mul_le_mul_of_nonneg_right hsq (hwp ω s hs')
        dsimp [a] at *
        linarith)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hwh.const_mul (h^2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hlower
    simp only [sub_zero, smul_eq_mul] at hlower
    have hmul := mul_le_mul_of_nonneg_left hWbound (sq_nonneg h)
    have hmul' := mul_le_mul_of_nonneg_left hhW hh.le
    have henergy : a*h/2 ≤ timeEnergy σ X t ω := by nlinarith
    have hpos : 0 < timeEnergy σ X t ω :=
      lt_of_lt_of_le (by positivity) henergy
    refine ⟨div_nonneg ht.le hpos.le, ?_⟩
    change t / timeEnergy σ X t ω ≤ 2/a + (4*t/a^2)*W
    calc
      _ ≤ t/(a*h/2) := div_le_div_of_nonneg_left ht.le (by positivity) henergy
      _ = _ := by
        dsimp [h, D]
        field_simp [ha.ne', ht.ne', hD.ne']
        <;> ring <;> simp
  let g := fun ω => 2/a + (4*t/a^2) * timeWeight w t ω
  have hg : Integrable g P :=
    (integrable_const (2/a)).add (hwi.const_mul (4*t/a^2))
  have hf : Integrable (fun ω => t / timeEnergy σ X t ω) P := by
    apply hg.mono_nonneg ((measurable_const.div hme).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun ω => (path ω).1)
    · exact Filter.Eventually.of_forall (fun ω => (path ω).2)
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ ω, g ω ∂P := integral_mono hf hg (fun ω => (path ω).2)
    _ = _ := by
      dsimp [g]
      rw [integral_add (integrable_const _) (hwi.const_mul _), integral_const_mul]
      simp [a, pow_mul]
      <;> ring <;> simp

