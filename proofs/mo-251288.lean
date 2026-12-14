import OMAStatements.S_mo_251288

open OMA.S_mo_251288

theorem OMA.solution : type_of% @OMA.S_mo_251288.main := by
  constructor
  · intro K V _ _ _ Q
    constructor
    · intro v
      constructor
      · simp [cliffordNorm, CliffordAlgebra.involute_ι, CliffordAlgebra.reverse_ι,
          CliffordAlgebra.ι_sq_scalar]
      · simp [cliffordNorm', CliffordAlgebra.reverse_ι, CliffordAlgebra.ι_sq_scalar]
    · intro x hx
      simp [cliffordNorm, cliffordNorm', hx]
  · intro heq
    let Q : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
    let x : CliffordAlgebra Q := CliffordAlgebra.ι Q 1
    have hx' : cliffordNorm' Q x = 1 := by
      simp [cliffordNorm', x, Q, CliffordAlgebra.reverse_ι, CliffordAlgebra.ι_sq_scalar]
    have hx_mem : x ∈ {y : CliffordAlgebra Q | cliffordNorm' Q y = 1} := hx'
    rw [← heq] at hx_mem
    have hx : cliffordNorm Q x = 1 := hx_mem
    have hx_neg : cliffordNorm Q x = -1 := by
      simp [cliffordNorm, x, Q, CliffordAlgebra.involute_ι, CliffordAlgebra.reverse_ι,
        CliffordAlgebra.ι_sq_scalar]
    have h1 : (-1 : CliffordAlgebra Q) = 1 := hx_neg.symm.trans hx
    let φ : CliffordAlgebra Q →ₐ[ℝ] ℝ :=
      CliffordAlgebra.lift Q ⟨LinearMap.id, fun v => by simp [Q, QuadraticMap.sq]⟩
    have hφ := congrArg φ h1
    simp only [map_neg, map_one] at hφ
    norm_num at hφ
