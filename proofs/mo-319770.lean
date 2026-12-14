import OMAStatements.S_mo_319770
import Mathlib

namespace OMA.W2687

lemma conj_mem_319770 (n : ℕ) (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have hA := A.2
  rw [Matrix.mem_specialUnitaryGroup_iff] at hA ⊢
  have e : (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) = (A : Matrix (Fin n) (Fin n) ℂ).map star := by
    ext i j; simp
  refine ⟨?_, ?_⟩
  · rw [e]; exact Matrix.map_star_mem_unitaryGroup_iff.mpr hA.1
  · have := RingHom.map_det (starRingEnd ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this, hA.2, map_one]

noncomputable def conjAut (n : ℕ) : MulAut (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  toFun A := ⟨(A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), conj_mem_319770 n A⟩
  invFun A := ⟨(A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ), conj_mem_319770 n A⟩
  left_inv A := by ext i j; simp
  right_inv A := by ext i j; simp
  map_mul' A B := by
    ext i j
    simp only [Submonoid.coe_mul]
    rw [Matrix.map_mul]

theorem aux319770 :
    (∀ n : ℕ, ∃ φ : MulAut (Matrix.specialUnitaryGroup (Fin n) ℂ),
      (∀ A, ((φ A : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        (A : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ)) ∧
      (∀ A, φ (φ A) = A)) ∧
    (∃ J : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∀ A : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        ((J * A * J⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (A : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)) := by
  refine ⟨fun n => ⟨conjAut n, fun A => rfl, fun A => ?_⟩, ?_⟩
  · ext i j; simp [conjAut]
  · have hJ : !![(0 : ℂ), 1; -1, 0] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
      · simp [Matrix.det_fin_two]
    refine ⟨⟨_, hJ⟩, fun A => ?_⟩
    have hA := A.2
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hA
    set M : Matrix (Fin 2) (Fin 2) ℂ := (A : Matrix (Fin 2) (Fin 2) ℂ) with hM
    have hadj : Matrix.adjugate M = star M := by
      have h1 : Matrix.adjugate M * M = 1 := by
        rw [Matrix.adjugate_mul, hA.2, one_smul]
      calc Matrix.adjugate M = Matrix.adjugate M * (M * star M) := by rw [hA.1, mul_one]
        _ = (Matrix.adjugate M * M) * star M := by rw [mul_assoc]
        _ = star M := by rw [h1, one_mul]
    rw [Matrix.adjugate_fin_two] at hadj
    have e00 := congrFun (congrFun hadj 0) 0
    have e01 := congrFun (congrFun hadj 0) 1
    have e10 := congrFun (congrFun hadj 1) 0
    have e11 := congrFun (congrFun hadj 1) 1
    simp [Matrix.star_apply] at e00 e01 e10 e11
    have hinv : (((⟨_, hJ⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = star !![(0 : ℂ), 1; -1, 0] := rfl
    simp only [Submonoid.coe_mul, hinv]
    try rw [← hM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.vecMul, dotProduct]
    · exact e00
    · exact e10
    · exact e01
    · exact e11

end OMA.W2687

theorem OMA.solution : type_of% @OMA.S_mo_319770.main := OMA.W2687.aux319770
