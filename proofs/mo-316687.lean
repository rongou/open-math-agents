import OMAStatements.S_mo_316687
import Mathlib.Tactic

open OMA.S_mo_316687

lemma W14_realify_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    realify (U * V) = realify U * realify V := by
  simp only [realify, Matrix.fromBlocks_multiply]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
      Complex.re_sum, Complex.im_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib] <;>
    refine Finset.sum_congr rfl (fun k _ => ?_) <;>
    simp only [Complex.mul_re, Complex.mul_im] <;> ring

lemma W14_realify_one (n : ℕ) : realify (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext (i|i) (j|j) <;> by_cases h : i = j <;> simp [realify, Matrix.one_apply, h]

lemma W14_realify_transpose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    (realify U).transpose = realify U.conjTranspose := by
  simp only [realify, Matrix.fromBlocks_transpose]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp

lemma W14_det_realify {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    ((realify U).det : ℂ) = U.det * (starRingEnd ℂ) U.det := by
  set A : Matrix (Fin n) (Fin n) ℂ := (U.map Complex.re).map Complex.ofReal with hA
  set B : Matrix (Fin n) (Fin n) ℂ := (U.map Complex.im).map Complex.ofReal with hB
  have h1 : ((realify U).det : ℂ) = (Matrix.fromBlocks A (-B) B A).det := by
    rw [show ((realify U).det : ℂ) = Complex.ofRealHom (realify U).det from rfl,
      RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext (i|i) (j|j) <;> simp [realify, A, B]
  have hU : U = A + Complex.I • B := by
    ext i j; simp [A, B]; rw [mul_comm]; exact (Complex.re_add_im _).symm
  have hUc : U.map (starRingEnd ℂ) = A - Complex.I • B := by
    ext i j; apply Complex.ext <;> simp [A, B]
  have hP : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hQ : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) (-Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hprod : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1 *
      Matrix.fromBlocks A (-B) B A *
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) (-Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1 =
      Matrix.fromBlocks (A + Complex.I • B) (-B) 0 (A - Complex.I • B) := by
    simp only [Matrix.fromBlocks_multiply]
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
        add_zero, zero_add] <;>
      match_scalars <;>
      first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq
  calc ((realify U).det : ℂ) = (Matrix.fromBlocks A (-B) B A).det := h1
    _ = (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1 *
      Matrix.fromBlocks A (-B) B A *
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) (0 : Matrix (Fin n) (Fin n) ℂ) (-Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 1).det := by
        rw [Matrix.det_mul, Matrix.det_mul, hP, hQ, one_mul, mul_one]
    _ = (Matrix.fromBlocks (A + Complex.I • B) (-B) 0 (A - Complex.I • B)).det := by rw [hprod]
    _ = (A + Complex.I • B).det * (A - Complex.I • B).det := Matrix.det_fromBlocks_zero₂₁ _ _ _
    _ = U.det * (starRingEnd ℂ) U.det := by
        rw [← hU, ← hUc, RingHom.map_det, RingHom.mapMatrix_apply]

theorem OMA.solution : type_of% @OMA.S_mo_316687.main := by
  intro n
  refine ⟨?_, W14_realify_one n, W14_realify_mul, ?_⟩
  · intro U V h
    simp only [realify] at h
    rw [Matrix.fromBlocks_inj] at h
    obtain ⟨h1, -, h3, -⟩ := h
    ext i j
    apply Complex.ext
    · have := congrFun (congrFun h1 i) j
      simpa using this
    · have := congrFun (congrFun h3 i) j
      simpa using this
  · intro U hU
    have hUU : U * U.conjTranspose = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
    constructor
    · rw [Matrix.mem_orthogonalGroup_iff, W14_realify_transpose, ← W14_realify_mul, hUU,
        W14_realify_one]
    · have hdet := W14_det_realify U
      have hu := Matrix.det_of_mem_unitary hU
      have h2 : U.det * (starRingEnd ℂ) U.det = 1 := by
        have := Unitary.mul_star_self_of_mem hu
        simpa [Complex.star_def] using this
      rw [h2] at hdet
      exact_mod_cast hdet
