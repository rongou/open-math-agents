import OMAStatements.S_mo_235774

open OMA.S_mo_235774
open MeasureTheory

private theorem gcQuad (c : ℝ) (i : Fin 2) :
    gradComponent (fun x : ℝ × ℝ => c * x.1 ^ 2) i =
      fun x => if i = 0 then (c * 2) * x.1 else 0 := by
  funext x
  by_cases hi : i = 0
  · simp only [gradComponent, hi, if_true, deriv_const_mul_field, deriv_pow_field]
    ring
  · simp [gradComponent, hi]

private theorem gcLin (c : ℝ) (i : Fin 2) :
    gradComponent (fun x : ℝ × ℝ => c * x.1) i =
      fun _ => if i = 0 then c else 0 := by
  funext x
  by_cases hi : i = 0
  · simp only [gradComponent, hi, if_true, deriv_const_mul_id]
  · simp [gradComponent, hi]

private theorem gcConst (c : ℝ) (i : Fin 2) :
    gradComponent (fun _ : ℝ × ℝ => c) i = fun _ => 0 := by
  funext x
  by_cases hi : i = 0 <;> simp [gradComponent, hi]

private theorem hQuadTrace (c : ℝ) (x : ℝ × ℝ) :
    (hessian (fun x : ℝ × ℝ => c * x.1 ^ 2) x).trace = c * 2 := by
  unfold Matrix.trace Matrix.diag
  rw [Fin.sum_univ_two]
  simp only [hessian, gcQuad, if_pos rfl]
  norm_num [gcLin, gcConst]

private theorem hLin (c : ℝ) (x : ℝ × ℝ) :
    hessian (fun x : ℝ × ℝ => c * x.1) x = 0 := by
  ext i j
  simp [hessian, gcLin, gcConst]

private theorem gaussPos :
    0 < ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) := by
  have h : (∫ t : ℝ, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  simp_rw [neg_add, Real.exp_add]
  change 0 < ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2)) * Real.exp (-(z.2 ^ 2))
      ∂(volume.prod volume)
  rw [integral_prod_mul (fun t : ℝ => Real.exp (-(t ^ 2)))
    (fun t : ℝ => Real.exp (-(t ^ 2))), h]
  positivity

theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  constructor
  · refine ⟨(fun x => (1 : ℝ) * x.1 ^ 2), (fun x => (-1 : ℝ) * x.1 ^ 2),
      by fun_prop, by fun_prop, ?_, ?_⟩
    · intro x
      ext i j
      unfold structureTensor
      simp only [gcQuad]
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp only [hi, hj, if_true, if_false, one_mul, neg_mul, neg_neg,
          neg_mul_neg] <;>
        apply integral_congr_ae <;> exact Filter.Eventually.of_forall (fun z => by ring)
    · rw [hQuadTrace, hQuadTrace]
      norm_num
  · refine ⟨(fun x => (0 : ℝ) * x.1), (fun x => (1 : ℝ) * x.1),
      by fun_prop, by fun_prop, ?_, ?_⟩
    · intro x
      rw [hLin, hLin]
    · unfold Matrix.trace Matrix.diag
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [structureTensor, gcLin]
      norm_num
      simpa [neg_add, add_comm] using ne_of_lt gaussPos
