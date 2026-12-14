import OMAStatements.S_mo_294677

open OMA.S_mo_294677
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro d hc hn hz hl
  let u : ℝ → SL3 := fun t =>
    ⟨Matrix.transvection (0 : Fin 3) 1 t,
      Matrix.det_transvection_of_ne (0 : Fin 3) 1 (by decide) t⟩
  have hu0 : u 0 = 1 := by
    apply Subtype.ext
    exact Matrix.transvection_zero 0 1
  have hu1 : u 1 ≠ 1 := by
    intro h
    have h' := congrArg (fun a : SL3 => a 0 1) h
    change Matrix.transvection (0 : Fin 3) 1 (1 : ℝ) 0 1 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 at h'
    norm_num [Matrix.transvection, Matrix.one_apply, Matrix.single_apply] at h'
  have hcu : Continuous u := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases h : (0 : Fin 3) = i ∧ (1 : Fin 3) = j
    · simp only [if_pos h]
      exact continuous_const.add continuous_id
    · simp only [if_neg h]
      exact continuous_const
  have hf : Continuous (fun t : ℝ => d (u t) 1) := hc.comp hcu
  have hzero : d (u 0) 1 = 0 := by
    rw [hu0]
    exact (hz 1 1).2 rfl
  refine ⟨d (u 1) 1, lt_of_le_of_ne (hn _ _) ?_, ?_⟩
  · exact fun h => hu1 ((hz _ _).1 h.symm)
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) ε hε
  let t : ℝ := δ / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have hdt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  have hb := hbound hdt
  change dist (d (u t) 1) (d (u 0) 1) < ε at hb
  rw [hzero, Real.dist_eq, sub_zero, abs_of_nonneg (hn _ _)] at hb
  let v : Fin 3 → ℝ := ![t, 1, t⁻¹]
  let y : SL3 := ⟨Matrix.diagonal v, by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change t * 1 * t⁻¹ = 1
    simp [ht.ne']⟩
  have heq : u t * y = y * u 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (Matrix.transvection (0 : Fin 3) 1 t * Matrix.diagonal v) i j =
      (Matrix.diagonal v * Matrix.transvection (0 : Fin 3) 1 (1 : ℝ)) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, v, mul_comm]
  refine ⟨u t, y, hb, ?_⟩
  rw [heq]
  simpa only [mul_one] using hl (u 1) 1 y
