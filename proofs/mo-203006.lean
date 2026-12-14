import OMAStatements.S_mo_203006

open OMA.S_mo_203006
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_203006.main := by
  classical
  constructor
  · intro n m h μ hμ f g hf hg
    dsimp
    have mf := hf.continuous.measurable
    have mg := hg.continuous.measurable
    have mj : Measurable (fun x => (f x, g x)) := mf.prodMk mg
    exact ⟨Measure.map_map measurable_fst mj,
      Measure.map_map measurable_snd mj,
      Measure.map_map (measurable_fst.add measurable_snd) mj⟩
  · let a : Coordinates 2 := fun _ => 0
    let b : Coordinates 2 := fun _ => 1
    let c : ℝ≥0∞ := 1 / 2
    let μ : Measure (Coordinates 2) := c • (Measure.dirac a + Measure.dirac b)
    let f : Coordinates 2 → ℝ := fun x => x 0
    let h : Coordinates 2 → ℝ := fun x => 1 - x 0
    have hf : ContDiff ℝ ⊤ f := contDiff_apply ℝ ℝ (0 : Fin 2)
    have hh : ContDiff ℝ ⊤ h := contDiff_const.sub hf
    have push (k : Coordinates 2 → ℝ) (hk : Measurable k) :
        μ.map k = c • (Measure.dirac (k a) + Measure.dirac (k b)) := by
      simp [μ, hk, Measure.map_dirac']
    have halves : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
      simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
    refine ⟨μ, f, f, h, ⟨?_⟩, hf, hf, hh, ?_, ?_⟩
    · simp [μ, c, Measure.add_apply, smul_eq_mul, mul_add, halves]
    · rw [push f hf.continuous.measurable, push h hh.continuous.measurable]
      simp [f, h, a, b, add_comm]
    · rw [push _ (hf.add hf).continuous.measurable,
        push _ (hf.add hh).continuous.measurable]
      intro eqm
      have he := congrArg (fun ν : Measure ℝ => ν ({1} : Set ℝ)) eqm
      norm_num [f, h, a, b, Measure.add_apply, Measure.smul_apply,
        smul_eq_mul, Measure.dirac_apply, Set.indicator, c, mul_add,
        halves] at he
