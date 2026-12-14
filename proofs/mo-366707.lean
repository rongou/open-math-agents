import OMAStatements.S_mo_366707

open OMA.S_mo_366707

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![a, b], ![c, d]]

private lemma det_minkowskiMat (x : Fin 4 → ℝ) :
    (minkowskiMat x).det =
      (x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2 - (x 2 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [minkowskiMat, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((x 0 : ℂ) + (x 3 : ℂ)) * ((x 0 : ℂ) - (x 3 : ℂ)) -
        ((x 1 : ℂ) - Complex.I * (x 2 : ℂ)) * ((x 1 : ℂ) + Complex.I * (x 2 : ℂ))
      = (x 0 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2 + Complex.I ^ 2 * (x 2 : ℂ) ^ 2 := by ring
    _ = (x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2 - (x 2 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2 := by rw [hI]; ring

private lemma minkowskiMat_conjTranspose (x : Fin 4 → ℝ) :
    (minkowskiMat x).conjTranspose = minkowskiMat x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.conjTranspose_apply]; simp [minkowskiMat, Complex.star_def, Complex.conj_I])
  ring

private lemma det_euclidMat (x : Fin 4 → ℝ) :
    (euclidMat x).det =
      (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [euclidMat, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((x 0 : ℂ) + Complex.I * (x 3 : ℂ)) * ((x 0 : ℂ) - Complex.I * (x 3 : ℂ)) -
        ((x 2 : ℂ) + Complex.I * (x 1 : ℂ)) * (-(x 2 : ℂ) + Complex.I * (x 1 : ℂ))
      = (x 0 : ℂ) ^ 2 - Complex.I ^ 2 * (x 3 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 -
        Complex.I ^ 2 * (x 1 : ℂ) ^ 2 := by ring
    _ = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2 := by rw [hI]; ring

private lemma conjTranspose_mul_invConjTranspose {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSL2C g) :
    g.conjTranspose * invConjTranspose g = 1 := by
  have hdet : star (g 0 0) * star (g 1 1) - star (g 0 1) * star (g 1 0) = 1 := by
    have h1 : star g.det = 1 := by rw [hg, star_one]
    rw [Matrix.det_fin_two, star_sub, star_mul, star_mul] at h1
    simpa [mul_comm] using h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply];
     simp [invConjTranspose])
  · calc star (g 0 0) * star (g 1 1) + -(star (g 1 0) * star (g 0 1))
        = star (g 0 0) * star (g 1 1) - star (g 0 1) * star (g 1 0) := by ring
      _ = 1 := hdet
  · ring
  · ring
  · calc -(star (g 0 1) * star (g 1 0)) + star (g 1 1) * star (g 0 0)
        = star (g 0 0) * star (g 1 1) - star (g 0 1) * star (g 1 0) := by ring
      _ = 1 := hdet

private lemma invConjTranspose_mul_conjTranspose {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSL2C g) :
    invConjTranspose g * g.conjTranspose = 1 := by
  have hdet : star (g 0 0) * star (g 1 1) - star (g 0 1) * star (g 1 0) = 1 := by
    have h1 : star g.det = 1 := by rw [hg, star_one]
    rw [Matrix.det_fin_two, star_sub, star_mul, star_mul] at h1
    simpa [mul_comm] using h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply];
     simp [invConjTranspose])
  · calc star (g 1 1) * star (g 0 0) + -(star (g 1 0) * star (g 0 1))
        = star (g 0 0) * star (g 1 1) - star (g 0 1) * star (g 1 0) := by ring
      _ = 1 := hdet
  · ring
  · ring
  · calc -(star (g 0 1) * star (g 1 0)) + star (g 0 0) * star (g 1 1)
        = star (g 0 0) * star (g 1 1) - star (g 0 1) * star (g 1 0) := by ring
      _ = 1 := hdet

private lemma invConjTranspose_eq_self_of_isSU2 {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) :
    invConjTranspose g = g := by
  calc invConjTranspose g = invConjTranspose g * (g.conjTranspose * g) := by rw [hg.1, mul_one]
    _ = (invConjTranspose g * g.conjTranspose) * g := (Matrix.mul_assoc _ _ _).symm
    _ = g := by rw [invConjTranspose_mul_conjTranspose hg.2, one_mul]

private lemma conjTranspose_mul_self_of_mul_conjTranspose {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSL2C g) (hgg : g * g.conjTranspose = 1) :
    g.conjTranspose * g = 1 := by
  have hinv : g = invConjTranspose g := by
    calc g = g * (g.conjTranspose * invConjTranspose g) := by
            rw [conjTranspose_mul_invConjTranspose hg, mul_one]
      _ = (g * g.conjTranspose) * invConjTranspose g := (Matrix.mul_assoc _ _ _).symm
      _ = invConjTranspose g := by rw [hgg, one_mul]
  calc g.conjTranspose * g = g.conjTranspose * invConjTranspose g := by rw [← hinv]
    _ = 1 := conjTranspose_mul_invConjTranspose hg

private lemma scalar_of_comm_diag_swap {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSL2C g)
    (hdiag : g * mat2 1 0 0 (-1) = mat2 1 0 0 (-1) * g)
    (hswap : g * mat2 0 1 1 0 = mat2 0 1 1 0 * g) :
    g = 1 ∨ g = -1 := by
  have h01 : g 0 1 = 0 := by
    have h := congrFun (congrFun hdiag 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      mul_neg, mul_one, zero_add, one_mul, zero_mul, add_zero] at h
    have h2 : (2 : ℂ) * g 0 1 = 0 := by
      calc (2 : ℂ) * g 0 1 = g 0 1 + g 0 1 := by ring
        _ = -g 0 1 + g 0 1 := congrArg (· + g 0 1) h.symm
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h10 : g 1 0 = 0 := by
    have h := congrFun (congrFun hdiag 1) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_zero, add_zero, zero_mul, neg_mul, one_mul, zero_add] at h
    have h2 : (2 : ℂ) * g 1 0 = 0 := by
      calc (2 : ℂ) * g 1 0 = g 1 0 + g 1 0 := by ring
        _ = -g 1 0 + g 1 0 := congrArg (· + g 1 0) h
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h0011 : g 0 0 = g 1 1 := by
    have h := congrFun (congrFun hswap 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp only [mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_zero, add_zero, zero_mul, one_mul, zero_add] at h
    exact h
  have hsq : g 0 0 * g 0 0 = 1 := by
    have hd : g.det = 1 := hg
    rw [Matrix.det_fin_two, h01, h10, ← h0011] at hd
    simpa using hd
  have hfac : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by
    calc (g 0 0 - 1) * (g 0 0 + 1) = g 0 0 * g 0 0 - 1 := by ring
      _ = 1 - 1 := by rw [hsq]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp hfac with h1 | h1
  · left
    have hg00 : g 0 0 = 1 := sub_eq_zero.mp h1
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg00, ← h0011, h01, h10]
  · right
    have hg00 : g 0 0 = -1 := eq_neg_of_add_eq_zero_left h1
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg00, ← h0011, h01, h10]

private lemma part1a :
    (∀ g, IsSL2C g → ∀ x : Fin 4 → ℝ,
        (g * minkowskiMat x * g.conjTranspose).det =
          ((x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2 - (x 2 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2) ∧
        (g * minkowskiMat x * g.conjTranspose).conjTranspose =
          g * minkowskiMat x * g.conjTranspose) ∧
    (∀ g, IsSL2C g →
      ((∀ x : Fin 4 → ℝ, g * minkowskiMat x * g.conjTranspose = minkowskiMat x) ↔
        g = 1 ∨ g = -1)) := by
  constructor
  · intro g hg x
    constructor
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hg, star_one, one_mul, mul_one]
      exact det_minkowskiMat x
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        minkowskiMat_conjTranspose, Matrix.mul_assoc]
  · intro g hg
    constructor
    · intro hfix
      have he0 : minkowskiMat ![1, 0, 0, 0] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMat]
      have hgg : g * g.conjTranspose = 1 := by
        have h := hfix ![1, 0, 0, 0]
        rw [he0, mul_one] at h
        exact h
      have hunit : g.conjTranspose * g = 1 := conjTranspose_mul_self_of_mul_conjTranspose hg hgg
      have hcomm : ∀ x : Fin 4 → ℝ, g * minkowskiMat x = minkowskiMat x * g := by
        intro x
        calc g * minkowskiMat x = g * minkowskiMat x * (g.conjTranspose * g) := by
                rw [hunit, mul_one]
          _ = (g * minkowskiMat x * g.conjTranspose) * g := by simp [Matrix.mul_assoc]
          _ = minkowskiMat x * g := by rw [hfix x]
      have hdiag : g * mat2 1 0 0 (-1) = mat2 1 0 0 (-1) * g := by
        have h := hcomm ![0, 0, 0, 1]
        have hm : minkowskiMat ![0, 0, 0, 1] = mat2 1 0 0 (-1) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMat, mat2]
        rwa [hm] at h
      have hswap : g * mat2 0 1 1 0 = mat2 0 1 1 0 * g := by
        have h := hcomm ![0, 1, 0, 0]
        have hm : minkowskiMat ![0, 1, 0, 0] = mat2 0 1 1 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMat, mat2]
        rwa [hm] at h
      exact scalar_of_comm_diag_swap hg hdiag hswap
    · rintro (rfl | rfl) x <;> simp

private lemma part1b :
    (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ → ∀ x : Fin 4 → ℝ,
        (g₁ * euclidMat x * g₂.conjTranspose).det =
          ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2)) ∧
    (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
      ((∀ x : Fin 4 → ℝ, g₁ * euclidMat x * g₂.conjTranspose = euclidMat x) ↔
        (g₁ = 1 ∧ g₂ = 1) ∨ (g₁ = -1 ∧ g₂ = -1))) := by
  constructor
  · intro g₁ g₂ hg₁ hg₂ x
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hg₁.2, hg₂.2, star_one,
      one_mul, mul_one]
    exact det_euclidMat x
  · intro g₁ g₂ hg₁ hg₂
    constructor
    · intro hfix
      have he0 : euclidMat ![1, 0, 0, 0] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [euclidMat]
      have h12 : g₁ = g₂ := by
        have h := hfix ![1, 0, 0, 0]
        rw [he0, mul_one] at h
        calc g₁ = g₁ * (g₂.conjTranspose * g₂) := by rw [hg₂.1, mul_one]
          _ = (g₁ * g₂.conjTranspose) * g₂ := (Matrix.mul_assoc _ _ _).symm
          _ = g₂ := by rw [h, one_mul]
      subst h12
      have hcomm : ∀ x : Fin 4 → ℝ, g₁ * euclidMat x = euclidMat x * g₁ := by
        intro x
        calc g₁ * euclidMat x = g₁ * euclidMat x * (g₁.conjTranspose * g₁) := by
                rw [hg₁.1, mul_one]
          _ = (g₁ * euclidMat x * g₁.conjTranspose) * g₁ := by simp [Matrix.mul_assoc]
          _ = euclidMat x * g₁ := by rw [hfix x]
      have hdiag : g₁ * mat2 1 0 0 (-1) = mat2 1 0 0 (-1) * g₁ := by
        have h := hcomm ![0, 0, 0, 1]
        have hm : euclidMat ![0, 0, 0, 1] = Complex.I • mat2 1 0 0 (-1) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [euclidMat, mat2]
        rw [hm, Matrix.mul_smul, Matrix.smul_mul] at h
        exact smul_right_injective _ Complex.I_ne_zero h
      have hswap : g₁ * mat2 0 1 1 0 = mat2 0 1 1 0 * g₁ := by
        have h := hcomm ![0, 1, 0, 0]
        have hm : euclidMat ![0, 1, 0, 0] = Complex.I • mat2 0 1 1 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [euclidMat, mat2]
        rw [hm, Matrix.mul_smul, Matrix.smul_mul] at h
        exact smul_right_injective _ Complex.I_ne_zero h
      rcases scalar_of_comm_diag_swap hg₁.2 hdiag hswap with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp

private lemma part2 :
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      IsSl2C A ↔ ∃! p : {X // IsSu2 X} × {Y // IsSu2 Y}, A = p.1.1 + Complex.I • p.2.1) ∧
    (∀ g, IsSL2C g →
      g.conjTranspose * invConjTranspose g = 1 ∧ invConjTranspose g * g.conjTranspose = 1) ∧
    (∀ g, IsSU2 g → invConjTranspose g = g) ∧
    (¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
      T.det ≠ 0 ∧ ∀ g, IsSL2C g → T * g = invConjTranspose g * T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    constructor
    · intro hA
      let X : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • (A - A.conjTranspose)
      let Y : Matrix (Fin 2) (Fin 2) ℂ := (-Complex.I * (2 : ℂ)⁻¹) • (A + A.conjTranspose)
      have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [star_inv₀, show star (2 : ℂ) = 2 by simp]
      have hX : IsSu2 X := by
        constructor
        · ext i j
          simp only [X, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_conjTranspose, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.neg_apply, smul_eq_mul, hstar2]
          ring
        · simp only [X, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
          have hst : star (A 0 0) + star (A 1 1) = 0 := by
            rw [← star_add, hA, star_zero]
          calc (2 : ℂ)⁻¹ * (A 0 0 - star (A 0 0)) + (2 : ℂ)⁻¹ * (A 1 1 - star (A 1 1))
              = (2 : ℂ)⁻¹ * ((A 0 0 + A 1 1) - (star (A 0 0) + star (A 1 1))) := by ring
            _ = (2 : ℂ)⁻¹ * (0 - 0) := by rw [hA, hst]
            _ = 0 := by ring
      have hY : IsSu2 Y := by
        constructor
        · ext i j
          simp only [Y, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_conjTranspose, Matrix.smul_apply, Matrix.add_apply,
            Matrix.neg_apply, smul_eq_mul, star_mul', star_neg, Complex.star_def, Complex.conj_I,
            neg_neg]
          rw [show (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ from hstar2]
          ring
        · simp only [Y, Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
          have hst : star (A 0 0) + star (A 1 1) = 0 := by
            rw [← star_add, hA, star_zero]
          calc (-Complex.I * (2 : ℂ)⁻¹) * (A 0 0 + star (A 0 0)) +
                (-Complex.I * (2 : ℂ)⁻¹) * (A 1 1 + star (A 1 1))
              = (-Complex.I * (2 : ℂ)⁻¹) * ((A 0 0 + A 1 1) + (star (A 0 0) + star (A 1 1))) := by
                  ring
            _ = (-Complex.I * (2 : ℂ)⁻¹) * (0 + 0) := by rw [hA, hst]
            _ = 0 := by ring
      refine ⟨(⟨X, hX⟩, ⟨Y, hY⟩), ?_, ?_⟩
      · ext i j
        simp only [X, Y, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        calc A i j = (2 : ℂ)⁻¹ * (A i j - A.conjTranspose i j) +
              (-Complex.I ^ 2 * (2 : ℂ)⁻¹) * (A i j + A.conjTranspose i j) := by rw [hI]; ring
          _ = (2 : ℂ)⁻¹ * (A i j - A.conjTranspose i j) +
              Complex.I * (-Complex.I * (2 : ℂ)⁻¹ * (A i j + A.conjTranspose i j)) := by ring
      · rintro ⟨⟨X', hX'⟩, ⟨Y', hY'⟩⟩ hEq
        have hEqDag : A.conjTranspose = -X' + Complex.I • Y' := by
          rw [hEq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX'.1, hY'.1,
            Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
        have hXeq : X' = X := by
          ext i j
          have h1 := congrFun (congrFun hEq i) j
          have h2 := congrFun (congrFun hEqDag i) j
          simp only [X, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
            smul_eq_mul] at h1 h2 ⊢
          rw [h1, h2]
          ring
        have hYeq : Y' = Y := by
          ext i j
          have h1 := congrFun (congrFun hEq i) j
          have h2 := congrFun (congrFun hEqDag i) j
          simp only [Y, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at h1 h2 ⊢
          rw [h1, h2]
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          calc Y' i j = (-Complex.I ^ 2) * Y' i j := by rw [hI]; ring
            _ = -Complex.I * (2 : ℂ)⁻¹ *
                (X' i j + Complex.I * Y' i j + (-X' i j + Complex.I * Y' i j)) := by ring
        exact Prod.ext (Subtype.ext hXeq) (Subtype.ext hYeq)
    · rintro ⟨⟨⟨X, hX⟩, ⟨Y, hY⟩⟩, hEq, _⟩
      unfold IsSl2C
      rw [hEq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc X 0 0 + Complex.I * Y 0 0 + (X 1 1 + Complex.I * Y 1 1)
          = (X 0 0 + X 1 1) + Complex.I * (Y 0 0 + Y 1 1) := by ring
        _ = 0 + Complex.I * 0 := by rw [hX.2, hY.2]
        _ = 0 := by ring
  · intro g hg
    exact ⟨conjTranspose_mul_invConjTranspose hg, invConjTranspose_mul_conjTranspose hg⟩
  · intro g hg
    exact invConjTranspose_eq_self_of_isSU2 hg
  · rintro ⟨T, hTdet, hT⟩
    let g0 : Matrix (Fin 2) (Fin 2) ℂ := mat2 (2 * Complex.I) 0 0 (-(Complex.I * (2 : ℂ)⁻¹))
    have hg0 : IsSL2C g0 := by
      unfold IsSL2C
      rw [Matrix.det_fin_two]
      simp only [g0, mat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      calc (2 * Complex.I) * -(Complex.I * (2 : ℂ)⁻¹) - 0 * 0
          = -Complex.I ^ 2 := by ring
        _ = 1 := by rw [hI]; ring
    have heq := hT g0 hg0
    have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [star_inv₀, show star (2 : ℂ) = 2 by simp]
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have h00 : T 0 0 = 0 := by
      have h := congrFun (congrFun heq 0) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp only [g0, mat2, invConjTranspose, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, add_zero, zero_mul, star_zero, neg_zero, star_neg,
        star_mul', Complex.star_def, Complex.conj_I, neg_mul, neg_neg] at h
      rw [show (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ from hstar2] at h
      have hmul : (3 * (2 : ℂ)⁻¹ * Complex.I) * T 0 0 = 0 := by
        calc (3 * (2 : ℂ)⁻¹ * Complex.I) * T 0 0
            = T 0 0 * (2 * Complex.I) - (2 : ℂ)⁻¹ * Complex.I * T 0 0 := by ring
          _ = (2 : ℂ)⁻¹ * Complex.I * T 0 0 - (2 : ℂ)⁻¹ * Complex.I * T 0 0 := by
                rw [h]; ring
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hI_ne)
    have h01 : T 0 1 = 0 := by
      have h := congrFun (congrFun heq 0) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp only [g0, mat2, invConjTranspose, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_add, add_zero, zero_mul, star_zero, neg_zero,
        star_neg, star_mul', Complex.star_def, Complex.conj_I, neg_mul, neg_neg] at h
      rw [show (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ from hstar2] at h
      have hmul : Complex.I * T 0 1 = 0 := by
        calc Complex.I * T 0 1
            = Complex.I * (2 : ℂ)⁻¹ * T 0 1 - T 0 1 * -(Complex.I * (2 : ℂ)⁻¹) := by ring
          _ = T 0 1 * -(Complex.I * (2 : ℂ)⁻¹) - T 0 1 * -(Complex.I * (2 : ℂ)⁻¹) := by
                rw [← h]
          _ = 0 := sub_self _
      exact (mul_eq_zero.mp hmul).resolve_left hI_ne
    have hT0 : T.det = 0 := by
      rw [Matrix.det_fin_two, h00, h01]
      ring
    exact hTdet hT0

private def J2 (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![star (u 1), -star (u 0)]

private lemma J2_antilinear : IsAntilinear2 J2 := by
  constructor
  · intro u v
    ext i; fin_cases i
    · simp [J2]
    · simp [J2]; ring
  · intro c u
    ext i; fin_cases i <;> simp [J2]

private lemma J2_invol (u : Fin 2 → ℂ) : J2 (J2 u) = -u := by
  ext i; fin_cases i <;> simp [J2]

private lemma J2_sl2c_intertwine {g : Matrix (Fin 2) (Fin 2) ℂ} (u : Fin 2 → ℂ) :
    J2 (Matrix.mulVec g u) = Matrix.mulVec (invConjTranspose g) (J2 u) := by
  ext i; fin_cases i
  · simp [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, invConjTranspose]; ring
  · simp [J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, invConjTranspose]

private lemma J2_su2_equiv {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) (u : Fin 2 → ℂ) :
    J2 (Matrix.mulVec g u) = Matrix.mulVec g (J2 u) := by
  rw [J2_sl2c_intertwine, invConjTranspose_eq_self_of_isSU2 hg]

private lemma no_real_struct_su2 :
    ¬ ∃ C, IsAntilinear2 C ∧
      (∀ g, IsSU2 g → ∀ u, C (Matrix.mulVec g u) = Matrix.mulVec g (C u)) ∧
      ∀ u, C (C u) = u := by
  rintro ⟨C, hCanti, hCeq, hCinv⟩
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  let gI : Matrix (Fin 2) (Fin 2) ℂ := mat2 Complex.I 0 0 (-Complex.I)
  have hgI : IsSU2 gI := by
    constructor
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;>
        simp [gI, mat2, Complex.star_def, Complex.conj_I, Complex.I_mul_I]
    · rw [Matrix.det_fin_two]
      simp [gI, mat2, Complex.I_mul_I]
  let gS : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 (-1) 0
  have hgS : IsSU2 gS := by
    constructor
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [gS, mat2]
    · rw [Matrix.det_fin_two]; simp [gS, mat2]
  have hge0 : Matrix.mulVec gI e0 = Complex.I • e0 := by
    ext i; fin_cases i <;> simp [gI, mat2, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hge1 : Matrix.mulVec gI e1 = (-Complex.I) • e1 := by
    ext i; fin_cases i <;> simp [gI, mat2, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hCe0_0 : C e0 0 = 0 := by
    have h := congrFun (hCeq gI hgI e0) 0
    rw [hge0, hCanti.2, Complex.star_def, Complex.conj_I] at h
    simp only [gI, mat2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h
    have h2 : (2 * Complex.I) * C e0 0 = 0 := by
      calc (2 * Complex.I) * C e0 0 = Complex.I * C e0 0 + Complex.I * C e0 0 := by ring
        _ = (-Complex.I) * C e0 0 + Complex.I * C e0 0 := congrArg (· + Complex.I * C e0 0) h.symm
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hCe1_1 : C e1 1 = 0 := by
    have h := congrFun (hCeq gI hgI e1) 1
    rw [hge1, hCanti.2, Complex.star_def, map_neg, Complex.conj_I, neg_neg] at h
    simp only [gI, mat2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at h
    have h2 : (2 * Complex.I) * C e1 1 = 0 := by
      calc (2 * Complex.I) * C e1 1 = Complex.I * C e1 1 + Complex.I * C e1 1 := by ring
        _ = (-Complex.I) * C e1 1 + Complex.I * C e1 1 := congrArg (· + Complex.I * C e1 1) h
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hSe0 : Matrix.mulVec gS e0 = (-1 : ℂ) • e1 := by
    ext i; fin_cases i <;> simp [gS, mat2, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrel : C e1 0 = -C e0 1 := by
    have h := congrFun (hCeq gS hgS e0) 0
    rw [hSe0, hCanti.2, star_neg, star_one] at h
    simp only [gS, mat2, Pi.smul_apply, smul_eq_mul, neg_one_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, zero_add] at h
    exact neg_eq_iff_eq_neg.mp h
  have hCe0_vec : C e0 = C e0 1 • e1 := by
    ext i; fin_cases i <;> simp [e1, hCe0_0]
  have hCC : C (C e0) 0 = -(star (C e0 1) * C e0 1) := by
    calc C (C e0) 0 = C (C e0 1 • e1) 0 := congrFun (congrArg C hCe0_vec) 0
      _ = (star (C e0 1) • C e1) 0 := by rw [hCanti.2]
      _ = star (C e0 1) * C e1 0 := rfl
      _ = -(star (C e0 1) * C e0 1) := by rw [hrel, mul_neg]
  have hone : -(star (C e0 1) * C e0 1) = 1 := by
    rw [← hCC, hCinv e0]
    simp [e0]
  have hre := congrArg Complex.re hone
  simp only [Complex.neg_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re, neg_mul, sub_neg_eq_add] at hre
  have hnonneg : 0 ≤ (C e0 1).re * (C e0 1).re + (C e0 1).im * (C e0 1).im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hneg : (C e0 1).re * (C e0 1).re + (C e0 1).im * (C e0 1).im = -1 := by
    calc (C e0 1).re * (C e0 1).re + (C e0 1).im * (C e0 1).im
        = -(-((C e0 1).re * (C e0 1).re + (C e0 1).im * (C e0 1).im)) := by ring
      _ = -1 := by rw [hre]
  rw [hneg] at hnonneg
  norm_num at hnonneg

private lemma part3 :
    (∃ J, IsAntilinear2 J ∧
      (∀ g, IsSU2 g → ∀ u, J (Matrix.mulVec g u) = Matrix.mulVec g (J u)) ∧
      ∀ u, J (J u) = -u) ∧
    (¬ ∃ C, IsAntilinear2 C ∧
      (∀ g, IsSU2 g → ∀ u, C (Matrix.mulVec g u) = Matrix.mulVec g (C u)) ∧
      ∀ u, C (C u) = u) ∧
    (¬ ∃ C, IsAntilinearDirac C ∧
      (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
        ∀ ψ, C (spin4DiracAct g₁ g₂ ψ) = spin4DiracAct g₁ g₂ (C ψ)) ∧
      ∀ ψ, C (C ψ) = ψ) ∧
    (∃ J, IsAntilinearDirac J ∧
      (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
        ∀ ψ, J (spin4DiracAct g₁ g₂ ψ) = spin4DiracAct g₁ g₂ (J ψ)) ∧
      ∀ ψ, J (J ψ) = -ψ) := by
  refine ⟨⟨J2, J2_antilinear, fun g hg u => J2_su2_equiv hg u, J2_invol⟩,
          no_real_struct_su2, ?_, ?_⟩
  · rintro ⟨C, hCanti, hCeq, hCinv⟩
    have h1SU : IsSU2 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      constructor <;> simp
    have hneg1SU : IsSU2 (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      constructor
      · simp
      · rw [Matrix.det_fin_two]; simp
    have hpres : ∀ u : Fin 2 → ℂ, (C (u, 0)).2 = 0 := by
      intro u
      have hact : spin4DiracAct (-1) 1 (u, 0) = (-1 : ℂ) • (u, 0) := by
        refine Prod.ext ?_ ?_
        · simp [spin4DiracAct, Matrix.neg_mulVec, Matrix.one_mulVec]
        · simp [spin4DiracAct]
      have h := congrArg Prod.snd (hCeq (-1) 1 hneg1SU h1SU (u, 0))
      rw [hact, hCanti.2, star_neg, star_one] at h
      simp only [spin4DiracAct, Matrix.one_mulVec, neg_smul, one_smul] at h
      ext i
      have hi := congrFun h i
      simp only [Pi.zero_apply] at hi ⊢
      have h2 : (2 : ℂ) * (C (u, 0)).2 i = 0 := by
        calc (2 : ℂ) * (C (u, 0)).2 i = (C (u, 0)).2 i + (C (u, 0)).2 i := by ring
          _ = -(C (u, 0)).2 i + (C (u, 0)).2 i := congrArg (· + (C (u, 0)).2 i) hi.symm
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    let C₁ : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun u => (C (u, 0)).1
    apply no_real_struct_su2
    refine ⟨C₁, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro u v
      have h := congrArg Prod.fst (hCanti.1 (u, 0) (v, 0))
      simpa [C₁] using h
    · intro c u
      have h := congrArg Prod.fst (hCanti.2 c (u, 0))
      simpa [C₁] using h
    · intro g hg u
      have h := congrArg Prod.fst (hCeq g 1 hg h1SU (u, 0))
      simpa [C₁, spin4DiracAct] using h
    · intro u
      have hpair : C (u, 0) = (C₁ u, 0) := Prod.ext rfl (hpres u)
      have h := congrArg Prod.fst (hCinv (u, 0))
      rw [hpair] at h
      exact h
  · refine ⟨fun ψ => (J2 ψ.1, J2 ψ.2), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      exact Prod.ext (J2_antilinear.1 x.1 y.1) (J2_antilinear.1 x.2 y.2)
    · intro c x
      exact Prod.ext (J2_antilinear.2 c x.1) (J2_antilinear.2 c x.2)
    · intro g₁ g₂ hg₁ hg₂ ψ
      exact Prod.ext (J2_su2_equiv hg₁ ψ.1) (J2_su2_equiv hg₂ ψ.2)
    · intro ψ
      exact Prod.ext (J2_invol ψ.1) (J2_invol ψ.2)

private lemma antilinear_eq_zero_of_diag_I_and_two {C : (Fin 2 → ℂ) → (Fin 2 → ℂ)}
    (hCanti : IsAntilinear2 C)
    (hI : ∀ u, C (Matrix.mulVec (mat2 Complex.I 0 0 (-Complex.I)) u) =
      Matrix.mulVec (mat2 Complex.I 0 0 (-Complex.I)) (C u))
    (hD : ∀ u, C (Matrix.mulVec (mat2 2 0 0 (2 : ℂ)⁻¹) u) =
      Matrix.mulVec (mat2 2 0 0 (2 : ℂ)⁻¹) (C u)) :
    ∀ u, C u = 0 := by
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  have hIe0 : Matrix.mulVec (mat2 Complex.I 0 0 (-Complex.I)) e0 = Complex.I • e0 := by
    ext i; fin_cases i <;> simp [mat2, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hIe1 : Matrix.mulVec (mat2 Complex.I 0 0 (-Complex.I)) e1 = (-Complex.I) • e1 := by
    ext i; fin_cases i <;> simp [mat2, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hDe0 : Matrix.mulVec (mat2 2 0 0 (2 : ℂ)⁻¹) e0 = (2 : ℂ) • e0 := by
    ext i; fin_cases i <;> simp [mat2, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hDe1 : Matrix.mulVec (mat2 2 0 0 (2 : ℂ)⁻¹) e1 = (2 : ℂ)⁻¹ • e1 := by
    ext i; fin_cases i <;> simp [mat2, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hstar2 : star (2 : ℂ) = 2 := by simp
  have hstar2i : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [star_inv₀, hstar2]
  have hCe0_0 : C e0 0 = 0 := by
    have h := congrFun (hI e0) 0
    rw [hIe0, hCanti.2, Complex.star_def, Complex.conj_I] at h
    simp only [mat2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h
    have h2 : (2 * Complex.I) * C e0 0 = 0 := by
      calc (2 * Complex.I) * C e0 0 = Complex.I * C e0 0 + Complex.I * C e0 0 := by ring
        _ = (-Complex.I) * C e0 0 + Complex.I * C e0 0 := congrArg (· + Complex.I * C e0 0) h.symm
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hCe0_1 : C e0 1 = 0 := by
    have h := congrFun (hD e0) 1
    rw [hDe0, hCanti.2, hstar2] at h
    simp only [mat2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at h
    have h3 : (3 * (2 : ℂ)⁻¹) * C e0 1 = 0 := by
      calc (3 * (2 : ℂ)⁻¹) * C e0 1 = 2 * C e0 1 - (2 : ℂ)⁻¹ * C e0 1 := by ring
        _ = (2 : ℂ)⁻¹ * C e0 1 - (2 : ℂ)⁻¹ * C e0 1 := by rw [h]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hCe1_0 : C e1 0 = 0 := by
    have h := congrFun (hD e1) 0
    rw [hDe1, hCanti.2, hstar2i] at h
    simp only [mat2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at h
    have h3 : (3 * (2 : ℂ)⁻¹) * C e1 0 = 0 := by
      calc (3 * (2 : ℂ)⁻¹) * C e1 0 = 2 * C e1 0 - (2 : ℂ)⁻¹ * C e1 0 := by ring
        _ = (2 : ℂ)⁻¹ * C e1 0 - (2 : ℂ)⁻¹ * C e1 0 := by rw [← h]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hCe1_1 : C e1 1 = 0 := by
    have h := congrFun (hI e1) 1
    rw [hIe1, hCanti.2, Complex.star_def, map_neg, Complex.conj_I, neg_neg] at h
    simp only [mat2, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at h
    have h2 : (2 * Complex.I) * C e1 1 = 0 := by
      calc (2 * Complex.I) * C e1 1 = Complex.I * C e1 1 + Complex.I * C e1 1 := by ring
        _ = (-Complex.I) * C e1 1 + Complex.I * C e1 1 := congrArg (· + Complex.I * C e1 1) h
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hCe0 : C e0 = 0 := by ext i; fin_cases i <;> simp [hCe0_0, hCe0_1]
  have hCe1 : C e1 = 0 := by ext i; fin_cases i <;> simp [hCe1_0, hCe1_1]
  intro u
  have hu : u = u 0 • e0 + u 1 • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  rw [hu, hCanti.1, hCanti.2, hCanti.2, hCe0, hCe1, smul_zero, smul_zero, add_zero]

private def CMaj (ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (J2 ψ.2, -J2 ψ.1)

private lemma CMaj_antilinear : IsAntilinearDirac CMaj := by
  constructor
  · intro x y
    refine Prod.ext (J2_antilinear.1 x.2 y.2) ?_
    change -J2 (x.1 + y.1) = -J2 x.1 + -J2 y.1
    rw [J2_antilinear.1, neg_add_rev, add_comm]
  · intro c x
    refine Prod.ext (J2_antilinear.2 c x.2) ?_
    change -J2 (c • x.1) = star c • (-J2 x.1)
    rw [J2_antilinear.2, smul_neg]

private lemma CMaj_invol (ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : CMaj (CMaj ψ) = ψ := by
  have h1 : J2 (-J2 ψ.1) = ψ.1 := by
    have hneg : J2 ((-1 : ℂ) • J2 ψ.1) = star (-1 : ℂ) • J2 (J2 ψ.1) := J2_antilinear.2 (-1) (J2 ψ.1)
    simp only [neg_smul, one_smul, star_neg, star_one, J2_invol, neg_neg] at hneg
    exact hneg
  refine Prod.ext h1 ?_
  change -J2 (J2 ψ.2) = ψ.2
  rw [J2_invol, neg_neg]

private lemma CMaj_sl2c_equiv {g : Matrix (Fin 2) (Fin 2) ℂ} (_hg : IsSL2C g)
    (ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    CMaj (spin13DiracAct g ψ) = spin13DiracAct g (CMaj ψ) := by
  have hinv_inv : invConjTranspose (invConjTranspose g) = g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [invConjTranspose]
  refine Prod.ext ?_ ?_
  · simp only [CMaj, spin13DiracAct, spin13LeftAct, spin13RightAct]
    rw [J2_sl2c_intertwine, hinv_inv]
  · simp only [CMaj, spin13DiracAct, spin13LeftAct, spin13RightAct]
    rw [J2_sl2c_intertwine, Matrix.mulVec_neg]

private lemma part4 :
    (∀ C, IsAntilinear2 C →
      (∀ g, IsSL2C g → ∀ u, C (spin13LeftAct g u) = spin13LeftAct g (C u)) →
      ∀ u, C u = 0) ∧
    (∀ C, IsAntilinear2 C →
      (∀ g, IsSL2C g → ∀ v, C (spin13RightAct g v) = spin13RightAct g (C v)) →
      ∀ v, C v = 0) ∧
    (∃ C, IsAntilinearDirac C ∧
      (∀ g, IsSL2C g → ∀ ψ, C (spin13DiracAct g ψ) = spin13DiracAct g (C ψ)) ∧
      (∀ ψ, C (C ψ) = ψ) ∧
      ∃ Φ : (Fin 4 → ℝ) → {ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ) // C ψ = ψ},
        Function.Bijective Φ ∧
        (∀ x y, (Φ (x + y)).1 = (Φ x).1 + (Φ y).1) ∧
        (∀ r : ℝ, ∀ x, (Φ (r • x)).1 = (r : ℂ) • (Φ x).1)) := by
  have hgI : IsSL2C (mat2 Complex.I 0 0 (-Complex.I)) := by
    unfold IsSL2C; rw [Matrix.det_fin_two]; simp [mat2, Complex.I_mul_I]
  have hgD : IsSL2C (mat2 2 0 0 (2 : ℂ)⁻¹) := by
    unfold IsSL2C; rw [Matrix.det_fin_two]; simp [mat2]
  have hgD' : IsSL2C (mat2 (2 : ℂ)⁻¹ 0 0 2) := by
    unfold IsSL2C; rw [Matrix.det_fin_two]; simp [mat2]
  refine ⟨?_, ?_, ?_⟩
  · intro C hCanti hCeq
    exact antilinear_eq_zero_of_diag_I_and_two hCanti (hCeq _ hgI) (hCeq _ hgD)
  · intro C hCanti hCeq
    have hIeq : invConjTranspose (mat2 Complex.I 0 0 (-Complex.I)) =
        mat2 Complex.I 0 0 (-Complex.I) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [invConjTranspose, mat2, Complex.star_def, Complex.conj_I]
    have hDeq : invConjTranspose (mat2 (2 : ℂ)⁻¹ 0 0 2) =
        mat2 2 0 0 (2 : ℂ)⁻¹ := by
      have hstar2i : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [star_inv₀, show star (2 : ℂ) = 2 by simp]
      ext i j; fin_cases i <;> fin_cases j <;> simp [invConjTranspose, mat2, hstar2i]
    refine antilinear_eq_zero_of_diag_I_and_two hCanti ?_ ?_
    · intro u
      have h := hCeq _ hgI u
      unfold spin13RightAct at h
      rwa [hIeq] at h
    · intro u
      have h := hCeq _ hgD' u
      unfold spin13RightAct at h
      rwa [hDeq] at h
  · refine ⟨CMaj, CMaj_antilinear, fun g hg ψ => CMaj_sl2c_equiv hg ψ, CMaj_invol, ?_⟩
    let mkU : (Fin 4 → ℝ) → (Fin 2 → ℂ) := fun x =>
      ![(x 0 : ℂ) + Complex.I * (x 1 : ℂ), (x 2 : ℂ) + Complex.I * (x 3 : ℂ)]
    let Φ : (Fin 4 → ℝ) → {ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ) // CMaj ψ = ψ} := fun x =>
      ⟨(mkU x, -J2 (mkU x)), by
        have h : CMaj (mkU x, -J2 (mkU x)) = (mkU x, -J2 (mkU x)) := by
          have h1 : J2 (-J2 (mkU x)) = mkU x := by
            have hneg := J2_antilinear.2 (-1 : ℂ) (J2 (mkU x))
            simp only [neg_smul, one_smul, star_neg, star_one, J2_invol, neg_neg] at hneg
            exact hneg
          exact Prod.ext h1 rfl
        exact h⟩
    refine ⟨Φ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y hxy
      have hu : mkU x = mkU y := congrArg (fun p => p.1.1) hxy
      have h0 : (mkU x) 0 = (mkU y) 0 := congrFun hu 0
      have h1 : (mkU x) 1 = (mkU y) 1 := congrFun hu 1
      have hr0 := congrArg Complex.re h0
      have hi0 := congrArg Complex.im h0
      have hr1 := congrArg Complex.re h1
      have hi1 := congrArg Complex.im h1
      simp only [mkU, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, one_mul, zero_add] at hr0 hi0 hr1 hi1
      ext k; fin_cases k <;> assumption
    · rintro ⟨⟨u, v⟩, hfix⟩
      let x : Fin 4 → ℝ := ![(u 0).re, (u 0).im, (u 1).re, (u 1).im]
      refine ⟨x, Subtype.ext (Prod.ext ?_ ?_)⟩
      · ext i; fin_cases i
        · apply Complex.ext <;> simp [Φ, mkU, x]
        · apply Complex.ext <;> simp [Φ, mkU, x]
      · have hu : mkU x = u := by
          ext i; fin_cases i
          · apply Complex.ext <;> simp [mkU, x]
          · apply Complex.ext <;> simp [mkU, x]
        have hv : -J2 u = v := congrArg Prod.snd hfix
        change -J2 (mkU x) = v
        rw [hu, hv]
    · intro x y
      have hmk : mkU (x + y) = mkU x + mkU y := by
        ext i; fin_cases i <;> simp [mkU] <;> ring
      refine Prod.ext hmk ?_
      change -J2 (mkU (x + y)) = -J2 (mkU x) + -J2 (mkU y)
      rw [hmk, J2_antilinear.1, neg_add_rev, add_comm]
    · intro r x
      have hmk : mkU (r • x) = (r : ℂ) • mkU x := by
        ext i; fin_cases i <;> simp [mkU] <;> ring
      have hJ : -J2 ((r : ℂ) • mkU x) = (r : ℂ) • (-J2 (mkU x)) := by
        rw [J2_antilinear.2, Complex.star_def, Complex.conj_ofReal, smul_neg]
      exact Prod.ext hmk (by simp [Φ, hmk, hJ])

theorem OMA.solution : type_of% @OMA.S_mo_366707.main :=
  ⟨part1a, part1b, part2, part3, part4⟩
