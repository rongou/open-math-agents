import OMAStatements.S_mo_265971

open OMA.S_mo_265971

namespace OMA.P_mo_265971

open Matrix

lemma cs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (v : ι → ℝ) (i : ι) : v i ^ 2 ≤ (v ⬝ᵥ A *ᵥ v) * A⁻¹ i i := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hsym : Aᵀ = A := by
    have h := hA.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  set e : ι → ℝ := Pi.single i 1 with he
  set y : ι → ℝ := A⁻¹ *ᵥ e with hy
  have hAy : A *ᵥ y = e := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hyA : y ᵥ* A = e := by
    rw [← Matrix.mulVec_transpose, hsym, hAy]
  have hyi : y i = A⁻¹ i i := by
    rw [hy, he, Matrix.mulVec_single_one]
    rfl
  have hyne : y ≠ 0 := by
    intro h0
    have : A *ᵥ y = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [hAy] at this
    have := congr_fun this i
    simp [e] at this
  have hpos : 0 < y i := by
    have h := hA.dotProduct_mulVec_pos hyne
    simp only [star_trivial] at h
    rwa [hAy, he, dotProduct_single_one] at h
  have key : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ A *ᵥ v) - 2 * t * v i + t ^ 2 * y i := by
    intro t
    have h := hA.posSemidef.dotProduct_mulVec_nonneg (v - t • y)
    simp only [star_trivial] at h
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAy, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_mulVec y A v, hyA, he, dotProduct_single_one,
      single_one_dotProduct, dotProduct_single_one] at h
    simp only [smul_eq_mul] at h
    nlinarith [h]
  have := key (v i / y i)
  rw [← hyi]
  have h2 : (v ⬝ᵥ A *ᵥ v) - 2 * (v i / y i) * v i + (v i / y i) ^ 2 * y i
      = ((v ⬝ᵥ A *ᵥ v) * y i - v i ^ 2) / y i := by
    field_simp
    ring
  rw [h2] at this
  have := (div_nonneg_iff.mp this)
  rcases this with ⟨h, _⟩ | ⟨_, h⟩
  · linarith
  · linarith

lemma gram_diag {n : ℕ} (A : Matrix (Index n) (Index n) ℝ)
    (W : Matrix (Index n) (Index n) ℤ) (j : Index n) :
    gram A W j j = (fun i => (W i j : ℝ)) ⬝ᵥ A *ᵥ (fun i => (W i j : ℝ)) := by
  simp only [S_mo_265971.gram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma gram_symm {n : ℕ} (A : Matrix (Index n) (Index n) ℝ) (hA : A.PosDef)
    (W : Matrix (Index n) (Index n) ℤ) : (gram A W)ᵀ = gram A W := by
  have hsym : Aᵀ = A := by
    have h := hA.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simp only [S_mo_265971.gram, Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]

end OMA.P_mo_265971

open OMA.P_mo_265971 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_265971.main := by
  intro n A μ hA hμ _ _
  constructor
  · rintro ⟨W, R, hdet, hR, hK⟩
    refine ⟨W, hdet, ?_, ?_⟩
    · intro i j
      apply Real.abs_le_sqrt
      have hd : gram A W j j = μ := by
        rw [hK]
        rcases j with j | j <;> simp [splitGram]
      have := cs A hA (fun i => (W i j : ℝ)) i
      rw [← gram_diag, hd] at this
      simpa using this
    · dsimp only
      rw [hK]
      simp only [splitGram, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂,
        Matrix.toBlocks_fromBlocks₁₂, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, hR, smul_smul]
      refine ⟨trivial, trivial, ?_⟩
      rw [← sq, Real.sq_sqrt (by nlinarith)]
  · rintro ⟨W, hdet, _, h11, h22, h12⟩
    set K := gram A W with hKdef
    have hsymK : Kᵀ = K := gram_symm A hA W
    have h21 : K.toBlocks₂₁ = K.toBlocks₁₂ᵀ := by
      ext i j
      have := congr_fun (congr_fun hsymK (Sum.inr i)) (Sum.inl j)
      simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using this.symm
    have hKb : K = Matrix.fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks K).symm
    rcases eq_or_lt_of_le hμ with h1 | h1
    · subst h1
      have h0 : K.toBlocks₁₂ = 0 := by
        have : K.toBlocks₁₂ * K.toBlocks₁₂ᴴ = 0 := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, h12]
          simp
        exact Matrix.self_mul_conjTranspose_eq_zero.mp this
      refine ⟨W, 1, hdet, by simp, ?_⟩
      rw [← hKdef, hKb, h21, h0, h11, h22]
      simp [splitGram]
    · set s := Real.sqrt (μ ^ 2 - 1) with hs
      have hs2 : s ^ 2 = μ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
      have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
      refine ⟨W, s⁻¹ • K.toBlocks₁₂, hdet, ?_, ?_⟩
      · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h12, smul_smul,
          smul_smul, ← hs2]
        rw [show s⁻¹ * s⁻¹ * s ^ 2 = 1 by field_simp, one_smul]
      · rw [← hKdef]
        conv_lhs => rw [hKb, h21, h11, h22]
        simp only [splitGram, Matrix.transpose_smul, smul_smul, ← hs,
          mul_inv_cancel₀ hspos.ne', one_smul]
