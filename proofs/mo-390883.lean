import OMAStatements.S_mo_390883
import Mathlib

open MeasureTheory OMA.S_mo_390883
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_390883.main := by
  intro Ω m P hp X α hX h
  left
  letI : MeasurableSpace Path := borel Path
  letI : BorelSpace Path := ⟨rfl⟩
  let M := MeasurableSpace.comap X (borel Path)
  have hx (t : ℝ≥0) : Measurable[M] (fun ω => X ω t) := by
    have hc : Continuous (fun p : Path => p t) := by fun_prop
    exact hc.measurable.comp (Measurable.of_comap_le le_rfl)
  have hle (t : ℝ≥0) : Filtration.natural (fun t ω => X ω t) (fun t => (hX t).stronglyMeasurable) t ≤ M := by
    simp only [Filtration.natural]
    exact iSup_le fun i => iSup_le fun _ => (hx i).comap_le
  have hm : Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod M] (Function.uncurry α) := by
    letI : MeasurableSpace Ω := M
    let cut (n : ℕ) (s : ℝ≥0) : Set.Iic (n : ℝ≥0) := ⟨min s (n : ℝ≥0), min_le_right s (n : ℝ≥0)⟩
    have hcut (n : ℕ) : Measurable (cut n) := by
      apply Measurable.subtype_mk
      exact measurable_id.min measurable_const
    have hn (n : ℕ) : Measurable (fun p : ℝ≥0 × Ω => α (cut n p.1) p.2) := by
      simpa [Function.comp_def] using
        (h (n : ℝ≥0)).comp
          (((hcut n).comp measurable_fst).prodMk
            (measurable_snd.mono le_rfl (hle n)))
    apply measurable_of_tendsto_metrizable hn
    apply tendsto_pi_nhds.mpr
    intro p
    obtain ⟨k, hk⟩ := exists_nat_ge p.1
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop k] with n hn'
    simp [cut, min_eq_left (hk.trans (Nat.cast_le.mpr hn')), Function.uncurry]
  have he : (inferInstance : MeasurableSpace ℝ≥0).prod M = MeasurableSpace.comap (fun p : ℝ≥0 × Ω => (p.1, X p.2)) ((inferInstance : MeasurableSpace ℝ≥0).prod (borel Path)) := by
    simp [M, MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, Function.comp_def]
  rw [he] at hm
  obtain ⟨f, hf, heq⟩ := hm.exists_eq_measurable_comp
  exact ⟨f, hf, fun t ω => congrFun heq (t, ω)⟩
