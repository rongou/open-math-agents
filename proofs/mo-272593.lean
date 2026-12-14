import OMAStatements.S_mo_272593

open OMA.S_mo_272593

theorem OMA.solution : type_of% @OMA.S_mo_272593.main := by
  refine ⟨?_, fun R _ x => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b c d
    unfold entries
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨a, b, c, d, rfl⟩
  · intro a b c
    unfold rel
    exact (MvPolynomial.isHomogeneous_C_mul_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
  · intro u
    constructor
    · intro h a b c
      have := h (Ideal.subset_span ⟨a, b, c, rfl⟩)
      simp [rel, RingHom.mem_ker] at this
      linear_combination this
    · intro h
      rw [relations, Ideal.span_le]
      rintro p ⟨a, b, c, rfl⟩
      simp [rel, RingHom.mem_ker]
      linear_combination h a b c
  · constructor
    · intro h a b c d
      have := h c d a b
      linear_combination this
    · intro h a b c d
      have : x a c * x b d = x b c * x a d := h c d a b
      linear_combination this
  · intro i u hu
    constructor
    · rintro ⟨_, h⟩
      refine ⟨fun c => x i c, fun a c => ?_, fun v hv => funext fun c => ?_⟩
      · have := h a i c
        rw [hu] at this
        linear_combination this
      · show v c = x i c
        rw [hv i c, hu, one_mul]
    · rintro ⟨v, hv, _⟩
      constructor
      · intro a b c d
        simp only [hv]
        ring
      · intro a b c
        simp only [hv]
        ring
  · intro i j hc hu
    obtain ⟨y, hy⟩ := hu.exists_left_inv
    refine ⟨fun a => y * x a j, ⟨hy, ?_⟩, ?_⟩
    · intro a b c
      show x a c * (y * x b j) = x b c * (y * x a j)
      have := hc a b c j
      linear_combination y * this
    · rintro w ⟨hw1, hw⟩
      funext b
      have := hw i b j
      rw [hw1] at this
      show w b = y * x b j
      linear_combination y * this - w b * hy
  · intro i j k u hk h hu
    have := h i k j
    rw [hk, mul_one] at this
    rw [this] at hu
    exact isUnit_of_mul_isUnit_right hu
  · intro u a b c
    simp
  · intro s q t v h
    simp [jac, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    linear_combination (q ^ 2 * s ^ 2 + q * s + 1) * h
  · intro i j u w hu hw h1 h2 k l
    have e1 := h1 k i l
    have e2 : x i l * w j = x i j * w l := h2 l j i
    rw [hu] at e1
    rw [hw] at e2
    linear_combination e1 + u k * e2
