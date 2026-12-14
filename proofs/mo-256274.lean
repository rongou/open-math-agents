import OMAStatements.S_mo_256274

open Matrix

private lemma kronecker_mul_eq {m n : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.kroneckerMap (· * ·) A₁ B₁ * Matrix.kroneckerMap (· * ·) A₂ B₂ =
      Matrix.kroneckerMap (· * ·) (A₁ * A₂) (B₁ * B₂) :=
  (Matrix.mul_kronecker_mul A₁ A₂ B₁ B₂).symm

private lemma kronecker_conjTranspose_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.kroneckerMap (· * ·) A B).conjTranspose =
      Matrix.kroneckerMap (· * ·) A.conjTranspose B.conjTranspose := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma isUnit_kronecker_left {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : IsUnit A) :
    IsUnit (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rcases hA with ⟨u, rfl⟩
  refine isUnit_iff_exists_inv.mpr ⟨Matrix.kroneckerMap (· * ·) u.inv 1, ?_⟩
  rw [kronecker_mul_eq, u.val_inv, mul_one, Matrix.one_kronecker_one]

private lemma isUnit_kronecker_right {m n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B) :
    IsUnit (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B) := by
  rcases hB with ⟨u, rfl⟩
  refine isUnit_iff_exists_inv.mpr ⟨Matrix.kroneckerMap (· * ·) 1 u.inv, ?_⟩
  rw [kronecker_mul_eq, mul_one, u.val_inv, Matrix.one_kronecker_one]

private lemma isUnit_conjTranspose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : IsUnit A) :
    IsUnit A.conjTranspose := by
  rcases hA with ⟨u, rfl⟩
  refine isUnit_iff_exists_inv.mpr ⟨u.inv.conjTranspose, ?_⟩
  rw [← Matrix.conjTranspose_mul, u.inv_val, Matrix.conjTranspose_one]

private lemma vec_eq_zero_of_mulVec_sq_sum_zero {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Matrix α α ℂ) (v : α → ℂ)
    (h : (P.conjTranspose * P + Q.conjTranspose * Q) *ᵥ v = 0) :
    P *ᵥ v = 0 ∧ Q *ᵥ v = 0 := by
  have hdot : dotProduct (star v) ((P.conjTranspose * P + Q.conjTranspose * Q) *ᵥ v) = 0 := by
    rw [h, dotProduct_zero]
  have hre :
      ∑ i : α, (‖(P *ᵥ v) i‖ ^ 2 + ‖(Q *ᵥ v) i‖ ^ 2) = 0 := by
    have h1 : dotProduct (star v) ((P.conjTranspose * P) *ᵥ v) =
        ∑ i : α, ((‖(P *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have h2 : dotProduct (star v) ((Q.conjTranspose * Q) *ᵥ v) =
        ∑ i : α, ((‖(Q *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2, ← Finset.sum_add_distrib] at hdot
    have hcast : ((∑ i : α, (‖(P *ᵥ v) i‖ ^ 2 + ‖(Q *ᵥ v) i‖ ^ 2) : ℝ) : ℂ) = 0 := by
      simpa [Complex.ofReal_sum, Complex.ofReal_add] using hdot
    exact Complex.ofReal_eq_zero.mp hcast
  have hall : ∀ i : α, ‖(P *ᵥ v) i‖ ^ 2 + ‖(Q *ᵥ v) i‖ ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hre i (Finset.mem_univ i)
  constructor <;> ext i
  · have hi := hall i
    have hP : ‖(P *ᵥ v) i‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(P *ᵥ v) i‖, sq_nonneg ‖(Q *ᵥ v) i‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hP)
  · have hi := hall i
    have hQ : ‖(Q *ᵥ v) i‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(P *ᵥ v) i‖, sq_nonneg ‖(Q *ᵥ v) i‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hQ)

private lemma mulVec_eq_zero_iff_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : IsUnit M) {v : α → ℂ} (hv : M *ᵥ v = 0) : v = 0 := by
  rcases isUnit_iff_exists_inv'.mp hM with ⟨N, hNM⟩
  calc
    v = (1 : Matrix α α ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (N * M) *ᵥ v := by rw [hNM]
    _ = N *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v N M).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

theorem OMA.solution : type_of% @OMA.S_mo_256274.main := by
  intro m n A B
  have hgram :
      (OMA.S_mo_256274.atiyahTensor A B).conjTranspose * OMA.S_mo_256274.atiyahTensor A B =
        Matrix.fromBlocks
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B.conjTranspose * B) +
            Matrix.kroneckerMap (· * ·) (A.conjTranspose * A) (1 : Matrix (Fin n) (Fin n) ℂ))
          0
          0
          (Matrix.kroneckerMap (· * ·) (A * A.conjTranspose) (1 : Matrix (Fin n) (Fin n) ℂ) +
            Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B * B.conjTranspose)) := by
    unfold OMA.S_mo_256274.atiyahTensor
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_neg, kronecker_conjTranspose_eq, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      kronecker_mul_eq, one_mul, mul_one, add_neg_cancel]
  refine ⟨hgram, ?_⟩
  intro hAB
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra hdet
  have hdet0 : (OMA.S_mo_256274.atiyahTensor A B).det = 0 := by
    simpa [isUnit_iff_ne_zero] using hdet
  obtain ⟨w, hw_ne, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hgram_w :
      ((OMA.S_mo_256274.atiyahTensor A B).conjTranspose * OMA.S_mo_256274.atiyahTensor A B) *ᵥ w = 0 := by
    rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  rw [hgram] at hgram_w
  let u : Fin m × Fin n → ℂ := fun x => w (Sum.inl x)
  let v : Fin m × Fin n → ℂ := fun x => w (Sum.inr x)
  have hw_eq : w = Sum.elim u v := by
    ext x
    cases x <;> rfl
  rw [hw_eq, Matrix.fromBlocks_mulVec] at hgram_w
  have hu0 :
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B.conjTranspose * B) +
        Matrix.kroneckerMap (· * ·) (A.conjTranspose * A) (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ u = 0 := by
    have := congr_fun hgram_w
    ext x
    have hx := this (Sum.inl x)
    simpa using hx
  have hv0 :
      (Matrix.kroneckerMap (· * ·) (A * A.conjTranspose) (1 : Matrix (Fin n) (Fin n) ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B * B.conjTranspose)) *ᵥ v = 0 := by
    have := congr_fun hgram_w
    ext x
    have hx := this (Sum.inr x)
    simpa using hx
  have hu_split :
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B *ᵥ u = 0 ∧
      Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ u = 0 := by
    have hP : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B).conjTranspose *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B.conjTranspose * B) := by
      rw [kronecker_conjTranspose_eq, Matrix.conjTranspose_one, kronecker_mul_eq, one_mul]
    have hQ : (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin n) (Fin n) ℂ)).conjTranspose *
        Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.kroneckerMap (· * ·) (A.conjTranspose * A) (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [kronecker_conjTranspose_eq, Matrix.conjTranspose_one, kronecker_mul_eq, one_mul]
    exact vec_eq_zero_of_mulVec_sq_sum_zero _ _ u (by rw [hP, hQ]; exact hu0)
  have hv_split :
      Matrix.kroneckerMap (· * ·) A.conjTranspose (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = 0 ∧
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B.conjTranspose *ᵥ v = 0 := by
    have hP : (Matrix.kroneckerMap (· * ·) A.conjTranspose (1 : Matrix (Fin n) (Fin n) ℂ)).conjTranspose *
        Matrix.kroneckerMap (· * ·) A.conjTranspose (1 : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.kroneckerMap (· * ·) (A * A.conjTranspose) (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [kronecker_conjTranspose_eq, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        kronecker_mul_eq, one_mul]
    have hQ : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B.conjTranspose).conjTranspose *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) B.conjTranspose =
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (B * B.conjTranspose) := by
      rw [kronecker_conjTranspose_eq, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
        kronecker_mul_eq, one_mul]
    exact vec_eq_zero_of_mulVec_sq_sum_zero _ _ v (by rw [hP, hQ]; exact hv0)
  have huv0 : u = 0 ∧ v = 0 := by
    rcases hAB with hA | hB
    · exact ⟨mulVec_eq_zero_iff_of_isUnit (isUnit_kronecker_left A hA) hu_split.2,
        mulVec_eq_zero_iff_of_isUnit (isUnit_kronecker_left A.conjTranspose (isUnit_conjTranspose A hA)) hv_split.1⟩
    · exact ⟨mulVec_eq_zero_iff_of_isUnit (isUnit_kronecker_right B hB) hu_split.1,
        mulVec_eq_zero_iff_of_isUnit (isUnit_kronecker_right B.conjTranspose (isUnit_conjTranspose B hB)) hv_split.2⟩
  apply hw_ne
  rw [hw_eq, huv0.1, huv0.2]
  ext x
  cases x <;> rfl
