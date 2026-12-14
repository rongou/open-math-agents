import OMAStatements.S_mo_335021

namespace OMA.P_mo_335021

open OMA.S_mo_335021

/-! ### Part 1: Coisotropic metabolic / hyperbolic splitting -/

private def topBlock {m r : ℕ} (X : Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin r ⊕ Fin r) (Fin m) ℝ :=
  Matrix.of fun i j => Sum.elim (fun k => X k j) (fun _ => 0) i

private lemma rightBlock_mul_diag {m r : ℕ}
    (C : Matrix (Fin m) (Fin r) ℝ) (D_inv : Matrix (Fin r) (Fin r) ℝ) :
    rightBlock C * Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 D_inv =
      rightBlock (C * D_inv) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases j with j | j
  · simp [rightBlock]
  · simp [rightBlock, Matrix.mul_apply]

private lemma rightBlock_mul_topBlock {m r : ℕ}
    (C : Matrix (Fin m) (Fin r) ℝ) (X : Matrix (Fin r) (Fin m) ℝ) :
    rightBlock C * topBlock X = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [rightBlock, topBlock]

private lemma rightBlock_mul_upper {m r : ℕ}
    (C : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin r) (Fin r) ℝ) :
    rightBlock C * Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) U 0 1 = rightBlock C := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases j with j | j
  · simp [rightBlock]
  · simp [rightBlock, Matrix.one_apply]

private lemma upper_mul_topBlock {m r : ℕ}
    (U : Matrix (Fin r) (Fin r) ℝ) (X : Matrix (Fin r) (Fin m) ℝ) :
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) U 0 1 * topBlock X = topBlock X := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases i with i | i
  · simp [topBlock, Matrix.one_apply]
  · simp [topBlock]

private lemma hypE_mul_topBlock {m r : ℕ}
    (E : Matrix (Fin r) (Fin r) ℝ) (C : Matrix (Fin m) (Fin r) ℝ) :
    Matrix.fromBlocks 0 (1 : Matrix (Fin r) (Fin r) ℝ) 1 E * topBlock (-C.transpose) =
      -(rightBlock C).transpose := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases i with i | i
  · simp [topBlock, rightBlock]
  · simp [topBlock, rightBlock, Matrix.one_apply]

private lemma topBlock_transpose_mul_hypE {m r : ℕ}
    (C : Matrix (Fin m) (Fin r) ℝ) (E : Matrix (Fin r) (Fin r) ℝ) :
    (topBlock (-C.transpose)).transpose *
      Matrix.fromBlocks 0 (1 : Matrix (Fin r) (Fin r) ℝ) 1 E =
      -rightBlock C := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rcases j with j | j
  · simp [topBlock, rightBlock]
  · simp [topBlock, rightBlock, Matrix.one_apply]

private lemma topBlock_add {m r : ℕ} (X Y : Matrix (Fin r) (Fin m) ℝ) :
    topBlock X + topBlock Y = topBlock (X + Y) := by
  ext i j
  rcases i with i | i <;> simp [topBlock]

private lemma topBlock_zero {m r : ℕ} :
    topBlock (0 : Matrix (Fin r) (Fin m) ℝ) = 0 := by
  ext i j
  rcases i with i | i <;> simp [topBlock]

private lemma coisotropic_step1 {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin r) ℝ)
    (D D_inv : Matrix (Fin r) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin r) ℝ)
    (hDD : D * D_inv = 1) :
    let P₁ : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
      Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 0 0 D_inv)
    P₁.transpose * coisotropicBlockMatrix A C D E * P₁ =
      coisotropicBlockMatrix A (C * D_inv) 1 (D_inv.transpose * E * D_inv) := by
  intro P₁
  have hDDt : D_inv.transpose * D.transpose = 1 := by
    rw [← Matrix.transpose_mul, hDD, Matrix.transpose_one]
  unfold coisotropicBlockMatrix
  simp only [P₁, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add]
  congr 1
  · exact rightBlock_mul_diag C D_inv
  · have h1 : Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 D_inv.transpose =
        (Matrix.fromBlocks 1 0 0 D_inv).transpose := by
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero]
    rw [h1, ← Matrix.transpose_mul, rightBlock_mul_diag C D_inv]
  · simp only [hDD, hDDt, Matrix.mul_assoc]

private lemma coisotropic_step2 {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin r) ℝ)
    (hE : E.transpose = E) :
    let P₂ : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
      Matrix.fromBlocks 1 0 (topBlock (-C.transpose))
        (Matrix.fromBlocks 1 (-((1 / 2 : ℝ) • E)) 0 1)
    let P₂_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
      Matrix.fromBlocks 1 0 (topBlock C.transpose)
        (Matrix.fromBlocks 1 ((1 / 2 : ℝ) • E) 0 1)
    P₂ * P₂_inv = 1 ∧ P₂_inv * P₂ = 1 ∧
      P₂.transpose * coisotropicBlockMatrix A C 1 E * P₂ = hyperbolicSplitMatrix A := by
  intro P₂ P₂_inv
  have hhalf : -(1 / 2 : ℝ) • E + E = (1 / 2 : ℝ) • E := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hhalf2 : -(1 / 2 : ℝ) • E + (1 / 2 : ℝ) • E = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [P₂, P₂_inv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, upper_mul_topBlock, topBlock_add,
      add_neg_cancel, neg_add_cancel, topBlock_zero, Matrix.fromBlocks_one]
  · simp only [P₂, P₂_inv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, upper_mul_topBlock, topBlock_add,
      add_neg_cancel, neg_add_cancel, topBlock_zero, Matrix.fromBlocks_one]
  · unfold coisotropicBlockMatrix hyperbolicSplitMatrix
    have hMP : Matrix.fromBlocks A (rightBlock C) (rightBlock C).transpose
          (Matrix.fromBlocks 0 (1 : Matrix (Fin r) (Fin r) ℝ) 1 E) * P₂ =
        Matrix.fromBlocks A (rightBlock C) 0
          (Matrix.fromBlocks 0 (1 : Matrix (Fin r) (Fin r) ℝ) 1 ((1 / 2 : ℝ) • E)) := by
      simp only [P₂, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
        rightBlock_mul_topBlock, rightBlock_mul_upper, hypE_mul_topBlock, add_neg_cancel]
      congr 1
      simp only [zero_add]
      simpa [neg_smul] using hhalf
    rw [Matrix.transpose_one, Matrix.mul_assoc, hMP]
    simp only [P₂, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_smul, hE, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
      topBlock_transpose_mul_hypE, add_neg_cancel]
    congr 1
    rw [← neg_smul, hhalf2]

private lemma hyperbolic_to_signedDiag {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    let P₃ : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
      Matrix.fromBlocks 1 0 0
        (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 1 1 (-1))
    let P₃_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
      Matrix.fromBlocks 1 0 0
        (Matrix.fromBlocks ((1 / 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ))
          ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) (-((1 / 2 : ℝ) • 1)))
    P₃ * P₃_inv = 1 ∧ P₃_inv * P₃ = 1 ∧
      P₃.transpose * hyperbolicSplitMatrix A * P₃ = signedDiagSplitMatrix A := by
  intro P₃ P₃_inv
  have h12 : ((1 / 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) +
      ((1 / 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : (1 : Matrix (Fin r) (Fin r) ℝ) + 1 = 2 • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
    ring
  have hm2 : (-(1 : Matrix (Fin r) (Fin r) ℝ)) + (-(1 : Matrix (Fin r) (Fin r) ℝ)) =
      -(2 • (1 : Matrix (Fin r) (Fin r) ℝ)) := by
    rw [← neg_add, h2]
  refine ⟨?_, ?_, ?_⟩
  · simp only [P₃, P₃_inv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      add_zero, zero_add, add_neg_cancel, h12, Matrix.fromBlocks_one]
  · simp only [P₃, P₃_inv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.mul_neg, neg_neg,
      add_zero, zero_add, add_neg_cancel, h12, Matrix.fromBlocks_one]
  · unfold hyperbolicSplitMatrix signedDiagSplitMatrix
    simp only [P₃, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add,
      add_neg_cancel, neg_add_cancel, h2, hm2]

private lemma coisotropic_splitting {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin r) ℝ)
    (D D_inv : Matrix (Fin r) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin r) ℝ)
    (hE : E.transpose = E) (hDD : D * D_inv = 1) (hDD' : D_inv * D = 1) :
    (∃ P P_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
      P * P_inv = 1 ∧ P_inv * P = 1 ∧
      P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A) ∧
    (∃ Q Q_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
      Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
      Q.transpose * coisotropicBlockMatrix A C D E * Q = signedDiagSplitMatrix A) := by
  let P₁ : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 0 0 D_inv)
  let P₁_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 0 0 D)
  have hP1 : P₁ * P₁_inv = 1 := by
    simp [P₁, P₁_inv, Matrix.fromBlocks_multiply, hDD', Matrix.fromBlocks_one]
  have hP1' : P₁_inv * P₁ = 1 := by
    simp [P₁, P₁_inv, Matrix.fromBlocks_multiply, hDD, Matrix.fromBlocks_one]
  let C' := C * D_inv
  let E' := D_inv.transpose * E * D_inv
  have hE' : E'.transpose = E' := by
    simp only [E', Matrix.transpose_mul, Matrix.transpose_transpose, hE, Matrix.mul_assoc]
  have hstep1 : P₁.transpose * coisotropicBlockMatrix A C D E * P₁ =
      coisotropicBlockMatrix A C' 1 E' :=
    coisotropic_step1 A C D D_inv E hDD
  let P₂ : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 (topBlock (-C'.transpose))
      (Matrix.fromBlocks 1 (-((1 / 2 : ℝ) • E')) 0 1)
  let P₂_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 (topBlock C'.transpose)
      (Matrix.fromBlocks 1 ((1 / 2 : ℝ) • E') 0 1)
  rcases coisotropic_step2 A C' E' hE' with ⟨hP2, hP2', hstep2⟩
  let P := P₁ * P₂
  let P_inv := P₂_inv * P₁_inv
  have hPP : P * P_inv = 1 := by
    calc
      P₁ * P₂ * (P₂_inv * P₁_inv) = P₁ * (P₂ * P₂_inv) * P₁_inv := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hP2, Matrix.mul_one, hP1]
  have hPP' : P_inv * P = 1 := by
    calc
      P₂_inv * P₁_inv * (P₁ * P₂) = P₂_inv * (P₁_inv * P₁) * P₂ := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hP1', Matrix.mul_one, hP2']
  have hP_cong : P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A := by
    calc
      (P₁ * P₂).transpose * coisotropicBlockMatrix A C D E * (P₁ * P₂)
          = P₂.transpose * (P₁.transpose * coisotropicBlockMatrix A C D E * P₁) * P₂ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P₂.transpose * coisotropicBlockMatrix A C' 1 E' * P₂ := by rw [hstep1]
      _ = hyperbolicSplitMatrix A := hstep2
  let P₃ : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 1 1 (-1))
  let P₃_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ :=
    Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks ((1 / 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ))
        ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1) (-((1 / 2 : ℝ) • 1)))
  rcases hyperbolic_to_signedDiag A with ⟨hP3, hP3', hstep3⟩
  let Q := P * P₃
  let Q_inv := P₃_inv * P_inv
  have hQQ : Q * Q_inv = 1 := by
    calc
      P * P₃ * (P₃_inv * P_inv) = P * (P₃ * P₃_inv) * P_inv := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hP3, Matrix.mul_one, hPP]
  have hQQ' : Q_inv * Q = 1 := by
    calc
      P₃_inv * P_inv * (P * P₃) = P₃_inv * (P_inv * P) * P₃ := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hPP', Matrix.mul_one, hP3']
  have hQ_cong : Q.transpose * coisotropicBlockMatrix A C D E * Q = signedDiagSplitMatrix A := by
    calc
      (P * P₃).transpose * coisotropicBlockMatrix A C D E * (P * P₃)
          = P₃.transpose * (P.transpose * coisotropicBlockMatrix A C D E * P) * P₃ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = P₃.transpose * hyperbolicSplitMatrix A * P₃ := by rw [hP_cong]
      _ = signedDiagSplitMatrix A := hstep3
  exact ⟨⟨P, P_inv, hPP, hPP', hP_cong⟩, ⟨Q, Q_inv, hQQ, hQQ', hQ_cong⟩⟩

/-! ### Part 2: Nondegeneracy of the hyperbolic plane block -/

private lemma hyperbolic_nondegenerate (r : ℕ) (v : Fin r ⊕ Fin r → ℝ)
    (hv : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) ℝ)
      (1 : Matrix (Fin r) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ) 0).mulVec v = 0) :
    v = 0 := by
  ext i
  rcases i with i | i
  · have h := congrFun hv (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h
    exact h
  · have h := congrFun hv (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h
    exact h

/-! ### Part 3: Symmetry, cyclic invariance, and antisymmetry of Wall's Maslov form -/

private lemma eq_neg_add_of_sum_zero {a b c : ℝ} (h : a + b + c = 0) : c = -(a + b) :=
  eq_neg_of_add_eq_zero_right h

private lemma wallForm_properties {n : ℕ} {A B C : Set (Fin n → ℝ × ℝ)}
    (hA : IsSympIsotropic A) (hB : IsSympIsotropic B) (hC : IsSympIsotropic C)
    {t₁ t₂ : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ)}
    (ht₁ : t₁ ∈ wallTripleSpace A B C) (ht₂ : t₂ ∈ wallTripleSpace A B C) :
    wallForm n t₁ t₂ = wallForm n t₂ t₁ ∧
    stdSympForm n t₁.1 t₂.2.1 = stdSympForm n t₁.2.1 t₂.2.2 ∧
    stdSympForm n t₁.2.1 t₂.2.2 = stdSympForm n t₁.2.2 t₂.1 ∧
    wallForm n (t₁.2.1, t₁.1, t₁.2.2) (t₂.2.1, t₂.1, t₂.2.2) = -wallForm n t₁ t₂ := by
  rcases ht₁ with ⟨ha1, hb1, hc1, hsum1⟩
  rcases ht₂ with ⟨ha2, hb2, hc2, hsum2⟩
  have hAA : stdSympForm n t₁.1 t₂.1 = 0 := hA t₁.1 ha1 t₂.1 ha2
  have hBB : stdSympForm n t₁.2.1 t₂.2.1 = 0 := hB t₁.2.1 hb1 t₂.2.1 hb2
  have hCC : stdSympForm n t₁.2.2 t₂.2.2 = 0 := hC t₁.2.2 hc1 t₂.2.2 hc2
  have hskew : ∀ u v : Fin n → ℝ × ℝ, stdSympForm n u v = -stdSympForm n v u := by
    intro u v
    unfold stdSympForm
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsymm : stdSympForm n t₁.1 t₂.2.1 = stdSympForm n t₂.1 t₁.2.1 := by
    have hdiff : stdSympForm n t₁.1 t₂.2.1 - stdSympForm n t₂.1 t₁.2.1 =
        stdSympForm n t₁.2.2 t₂.2.2 - stdSympForm n t₁.1 t₂.1 - stdSympForm n t₁.2.1 t₂.2.1 := by
      unfold stdSympForm
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hsum1 i with ⟨hx1, hy1⟩
      rcases hsum2 i with ⟨hx2, hy2⟩
      rw [eq_neg_add_of_sum_zero hx1, eq_neg_add_of_sum_zero hy1,
        eq_neg_add_of_sum_zero hx2, eq_neg_add_of_sum_zero hy2]
      ring
    rw [hCC, hAA, hBB, sub_zero, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hcyc1 : stdSympForm n t₁.1 t₂.2.1 = stdSympForm n t₁.2.1 t₂.2.2 := by
    have h1 : stdSympForm n t₁.2.1 t₂.2.2 =
        -(stdSympForm n t₁.2.1 t₂.1 + stdSympForm n t₁.2.1 t₂.2.1) := by
      unfold stdSympForm
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hsum2 i with ⟨hx2, hy2⟩
      rw [eq_neg_add_of_sum_zero hx2, eq_neg_add_of_sum_zero hy2]
      ring
    rw [h1, hBB, add_zero, hskew t₁.2.1 t₂.1, neg_neg, hsymm]
  have hcyc2 : stdSympForm n t₁.2.1 t₂.2.2 = stdSympForm n t₁.2.2 t₂.1 := by
    have h1 : stdSympForm n t₁.2.2 t₂.1 =
        -(stdSympForm n t₁.1 t₂.1 + stdSympForm n t₁.2.1 t₂.1) := by
      unfold stdSympForm
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rcases hsum1 i with ⟨hx1, hy1⟩
      rw [eq_neg_add_of_sum_zero hx1, eq_neg_add_of_sum_zero hy1]
      ring
    rw [h1, hAA, zero_add, hskew t₁.2.1 t₂.1, neg_neg, ← hsymm, hcyc1]
  have hanti : wallForm n (t₁.2.1, t₁.1, t₁.2.2) (t₂.2.1, t₂.1, t₂.2.2) = -wallForm n t₁ t₂ := by
    unfold wallForm
    dsimp only
    rw [hskew t₁.2.1 t₂.1, ← hsymm]
  exact ⟨hsymm, hcyc1, hcyc2, hanti⟩

/-! ### Part 4: Explicit non-zero Wall Maslov defect in (ℝ², ω) -/

private lemma wall_nonzero_defect :
    let A : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).2 = 0}
    let B : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = 0}
    let C : Set (Fin 1 → ℝ × ℝ) := {u | (u 0).1 = (u 0).2}
    IsSympIsotropic A ∧ IsSympIsotropic B ∧ IsSympIsotropic C ∧
    (∃ t ∈ wallTripleSpace A B C, wallForm 1 t t = 1) ∧
    (∀ t ∈ wallTripleSpace A B C, (t.2.2 0).1 ≠ 0 → 0 < wallForm 1 t t) ∧
    (∀ t ∈ wallTripleSpace B A C, (t.2.2 0).1 ≠ 0 → wallForm 1 t t < 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    unfold stdSympForm
    rw [Fintype.sum_unique]
    change (u 0).1 * (v 0).2 - (u 0).2 * (v 0).1 = 0
    rw [hu, hv]
    ring
  · intro u hu v hv
    unfold stdSympForm
    rw [Fintype.sum_unique]
    change (u 0).1 * (v 0).2 - (u 0).2 * (v 0).1 = 0
    rw [hu, hv]
    ring
  · intro u hu v hv
    unfold stdSympForm
    rw [Fintype.sum_unique]
    change (u 0).1 * (v 0).2 - (u 0).2 * (v 0).1 = 0
    rw [hu, hv]
    ring
  · refine ⟨(fun _ => (-1, 0), fun _ => (0, -1), fun _ => (1, 1)), ?_, ?_⟩
    · refine ⟨by simp, by simp, by simp, ?_⟩
      intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      constructor <;> ring
    · unfold wallForm stdSympForm
      rw [Fintype.sum_unique]
      change (-1 : ℝ) * (-1) - 0 * 0 = 1
      ring
  · intro t ht hne
    rcases ht with ⟨ha, hb, hc, hsum⟩
    rcases hsum 0 with ⟨hx, hy⟩
    have ha' : (t.1 0).2 = 0 := ha
    have hb' : (t.2.1 0).1 = 0 := hb
    have hc' : (t.2.2 0).1 = (t.2.2 0).2 := hc
    rw [hb', add_zero] at hx
    rw [ha', zero_add, ← hc'] at hy
    have h1 : (t.1 0).1 = -(t.2.2 0).1 := eq_neg_of_add_eq_zero_left hx
    have h2 : (t.2.1 0).2 = -(t.2.2 0).1 := eq_neg_of_add_eq_zero_left hy
    unfold wallForm stdSympForm
    rw [Fintype.sum_unique]
    change 0 < (t.1 0).1 * (t.2.1 0).2 - (t.1 0).2 * (t.2.1 0).1
    rw [h1, h2, ha', hb']
    have hval : -(t.2.2 0).1 * -(t.2.2 0).1 - 0 * 0 = (t.2.2 0).1 ^ 2 := by ring
    rw [hval]
    exact sq_pos_of_ne_zero hne
  · intro t ht hne
    rcases ht with ⟨hb, ha, hc, hsum⟩
    rcases hsum 0 with ⟨hx, hy⟩
    have hb' : (t.1 0).1 = 0 := hb
    have ha' : (t.2.1 0).2 = 0 := ha
    have hc' : (t.2.2 0).1 = (t.2.2 0).2 := hc
    rw [hb', zero_add] at hx
    rw [ha', add_zero, ← hc'] at hy
    have h1 : (t.1 0).2 = -(t.2.2 0).1 := eq_neg_of_add_eq_zero_left hy
    have h2 : (t.2.1 0).1 = -(t.2.2 0).1 := eq_neg_of_add_eq_zero_left hx
    unfold wallForm stdSympForm
    rw [Fintype.sum_unique]
    change (t.1 0).1 * (t.2.1 0).2 - (t.1 0).2 * (t.2.1 0).1 < 0
    rw [h1, h2, ha', hb']
    have hval : 0 * 0 - -(t.2.2 0).1 * -(t.2.2 0).1 = -((t.2.2 0).1 ^ 2) := by ring
    rw [hval]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hne)

end OMA.P_mo_335021

theorem OMA.solution : type_of% @OMA.S_mo_335021.main := by
  open OMA.S_mo_335021 OMA.P_mo_335021 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m r A C D D_inv E _ hE hDD hDD'
    exact coisotropic_splitting A C D D_inv E hE hDD hDD'
  · exact hyperbolic_nondegenerate
  · intro n A B C hA hB hC t₁ ht₁ t₂ ht₂
    exact wallForm_properties hA hB hC ht₁ ht₂
  · exact wall_nonzero_defect
