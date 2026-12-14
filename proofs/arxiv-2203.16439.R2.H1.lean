import OMAReductions.R_arxiv_2203_16439_R2

/-!
Credit: @bigdegenenergy

Step H1 of reduction R2 of arxiv-2203.16439 (self-dual Hadamard bent sequences):
the case `m = 2^k`. Kronecker products of the 4x4 matrix `J - 2I` (with the all-ones
eigenvector, eigenvalue 2) give Hadamard matrices of order `4^(k+1)` with a `±1`
eigenvector of eigenvalue `2^(k+1)`.
-/

open Matrix Kronecker

namespace OMA.SD_aux

def SD (n : ℕ) (c : ℤ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ,
    ((∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = ((n : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) ∧
    ∃ X : Fin n → ℤ, (∀ i, X i = 1 ∨ X i = -1) ∧ H.mulVec X = c • X

theorem sd_base : SD 4 2 := by
  refine ⟨!![1, 1, 1, -1; 1, 1, -1, 1; 1, -1, 1, 1; -1, 1, 1, 1], ⟨?_, ?_⟩, fun _ => 1, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · intro i; exact Or.inl rfl
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem sd_comb {a b : ℕ} {c₁ c₂ : ℤ} (h₁ : SD a c₁) (h₂ : SD b c₂) : SD (a * b) (c₁ * c₂) := by
  obtain ⟨H₁, ⟨hE₁, hP₁⟩, X₁, hX₁, hV₁⟩ := h₁
  obtain ⟨H₂, ⟨hE₂, hP₂⟩, X₂, hX₂, hV₂⟩ := h₂
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  let K : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ := H₁ ⊗ₖ H₂
  have hK : K * K.transpose = ((a * b : ℕ) : ℤ) • (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ) := by
    show (H₁ ⊗ₖ H₂) * (H₁ ⊗ₖ H₂).transpose = _
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, hP₁, hP₂,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
    push_cast
    rfl
  refine ⟨K.submatrix e.symm e.symm, ⟨?_, ?_⟩, fun i => X₁ (e.symm i).1 * X₂ (e.symm i).2, ?_, ?_⟩
  · intro i j
    show H₁ _ _ * H₂ _ _ = 1 ∨ H₁ _ _ * H₂ _ _ = -1
    rcases hE₁ (e.symm i).1 (e.symm j).1 with h | h <;>
      rcases hE₂ (e.symm i).2 (e.symm j).2 with h' | h' <;> simp [h, h']
  · have : (K.submatrix e.symm e.symm).transpose = K.transpose.submatrix e.symm e.symm := by
      rw [Matrix.transpose_submatrix]
    rw [this, Matrix.submatrix_mul_equiv, hK]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      EmbeddingLike.apply_eq_iff_eq]
  · intro i
    rcases hX₁ (e.symm i).1 with h | h <;> rcases hX₂ (e.symm i).2 with h' | h' <;> simp [h, h']
  · ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul]
    rw [Equiv.sum_comp e.symm (fun p => K (e.symm i) p * (X₁ p.1 * X₂ p.2))]
    generalize e.symm i = q
    have g₁ : ∑ p, H₁ q.1 p * X₁ p = c₁ * X₁ q.1 := by
      have := congrFun hV₁ q.1
      simpa [Matrix.mulVec, dotProduct] using this
    have g₂ : ∑ p, H₂ q.2 p * X₂ p = c₂ * X₂ q.2 := by
      have := congrFun hV₂ q.2
      simpa [Matrix.mulVec, dotProduct] using this
    have : ∑ p : Fin a × Fin b, K q p * (X₁ p.1 * X₂ p.2)
        = (∑ p, H₁ q.1 p * X₁ p) * (∑ p, H₂ q.2 p * X₂ p) := by
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      show H₁ q.1 p1 * H₂ q.2 p2 * (X₁ p1 * X₂ p2) = _
      ring
    rw [this, g₁, g₂]
    ring

theorem sd_pow (k : ℕ) : SD (4 ^ (k + 1)) (2 ^ (k + 1)) := by
  induction k with
  | zero => simpa using sd_base
  | succ k ih =>
    have := sd_comb ih sd_base
    rwa [← pow_succ, ← pow_succ] at this

end OMA.SD_aux

theorem OMA.solution : OMA.R_arxiv_2203_16439_R2.H1 := by
  intro m ⟨k, hk⟩
  subst hk
  have e : (2 * 2 ^ k) ^ 2 = 4 ^ (k + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_pow, ← pow_mul]
    ring
  have e2 : (2 * ((2 ^ k : ℕ) : ℤ)) = 2 ^ (k + 1) := by push_cast; ring
  have key : OMA.SD_aux.SD ((2 * 2 ^ k) ^ 2) (2 * ((2 ^ k : ℕ) : ℤ)) := by
    rw [e, e2]; exact OMA.SD_aux.sd_pow k
  exact key
