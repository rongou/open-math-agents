import OMAStatements.S_mo_195892

open OMA.S_mo_195892
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_195892.main := by
  classical
  intro Ω _ _ μ _ _ V hV
  let f : V → Ω → ℝ := fun v x => if x = (v : Ω) then 1 else 0
  let Z : Ω → ℝ := fun x => if x ∈ V then 1 else 0
  have hVne : V.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    apply hV
    rw [h]
    exact MeasurableSet.empty
  have hf_eq (v : V) :
      f v = Set.indicator ({(v : Ω)} : Set Ω) (fun _ => (1 : ℝ)) := by
    funext x
    simp [f, Set.indicator]
  have hf_meas : ∀ v, Measurable (f v) := by
    intro v
    rw [hf_eq]
    exact measurable_const.indicator (measurableSet_singleton _)
  have hf_bounds : ∀ v x, 0 ≤ f v x ∧ f v x ≤ 1 := by
    intro v x
    dsimp [f]
    split_ifs <;> norm_num
  have hf_int : ∀ v, ∫ x, f v x ∂μ = 0 := by
    intro v
    rw [hf_eq, integral_indicator (measurableSet_singleton ((v : Ω)))]
    simp
  have hZ_lub : ∀ x, IsLUB (Set.range (fun v => f v x)) (Z x) := by
    intro x
    constructor
    · intro y hy
      rcases hy with ⟨v, rfl⟩
      by_cases hx : x ∈ V
      · have hbound : f v x ≤ 1 := (hf_bounds v x).2
        have hZx : Z x = 1 := by simp [Z, hx]
        rw [hZx]
        exact hbound
      · have hxv : x ≠ (v : Ω) := by
          intro h
          apply hx
          rw [h]
          exact v.property
        have hf0 : f v x = 0 := by simp [f, hxv]
        have hZ0 : Z x = 0 := by simp [Z, hx]
        simp only [hf0, hZ0, le_refl]
    · intro b hb
      by_cases hx : x ∈ V
      · let v : V := ⟨x, hx⟩
        have hb1 : f v x ≤ b := hb ⟨v, rfl⟩
        have hf1 : f v x = 1 := by simp [f, v]
        have hZ1 : Z x = 1 := by simp [Z, hx]
        calc
          Z x = 1 := hZ1
          _ = f v x := hf1.symm
          _ ≤ b := hb1
      · obtain ⟨x0, hx0⟩ := hVne
        let v0 : V := ⟨x0, hx0⟩
        have hb0 : f v0 x ≤ b := hb ⟨v0, rfl⟩
        have hxv : x ≠ (v0 : Ω) := by
          intro h
          apply hx
          rw [h]
          exact v0.property
        have hf0 : f v0 x = 0 := by simp [f, hxv]
        have hZ0 : Z x = 0 := by simp [Z, hx]
        calc
          Z x = 0 := hZ0
          _ = f v0 x := hf0.symm
          _ ≤ b := hb0
  have hV_preimage : V = Z ⁻¹' ({1} : Set ℝ) := by
    ext x
    by_cases hx : x ∈ V <;> simp [Z, hx]
  have hZ_not : ¬ Measurable Z := by
    intro hZm
    apply hV
    rw [hV_preimage]
    exact hZm (measurableSet_singleton 1)
  have htail : {x | 0 < Z x} = V := by
    ext x
    by_cases hx : x ∈ V <;> simp [Z, hx]
  refine ⟨f, Z, hf_meas, hf_bounds, hf_int, hZ_lub, hZ_not, ?_⟩
  rw [htail]
  exact hV
