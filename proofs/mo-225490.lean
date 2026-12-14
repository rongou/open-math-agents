import OMAStatements.S_mo_225490

open OMA.S_mo_225490

open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_225490

noncomputable def bdHom (r n : ℕ) :
    Matrix (Fin r) (Fin r) ℂ →⋆ₐ[ℂ] Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ where
  toFun B := Matrix.blockDiagonal (fun _ : Fin n => B)
  map_one' := Matrix.blockDiagonal_one
  map_mul' A B := by
    rw [← Matrix.blockDiagonal_mul]
  map_zero' := Matrix.blockDiagonal_zero
  map_add' A B := by
    rw [← Matrix.blockDiagonal_add]
    rfl
  commutes' c := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply, Prod.mk.injEq]
    by_cases h1 : k = k' <;> by_cases h2 : i = j <;> simp [h1, h2]
  map_star' A := by
    show Matrix.blockDiagonal (fun _ : Fin n => Matrix.conjTranspose A) =
      Matrix.conjTranspose (Matrix.blockDiagonal (fun _ : Fin n => A))
    rw [Matrix.blockDiagonal_conjTranspose]

end OMA.P_mo_225490

theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n hr hn A
  have hc : (Matrix.blockDiagonal (fun _ : Fin n => A)).trace /
      (Fintype.card (Fin r × Fin n) : ℂ) = A.trace / Fintype.card (Fin r) := by
    rw [Matrix.trace_blockDiagonal]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      nsmul_eq_mul, Nat.cast_mul]
    rw [mul_comm (r : ℂ) (n : ℂ), mul_div_mul_left _ _ hn']
  have key : traceFree (Matrix.blockDiagonal (fun _ : Fin n => A)) =
      OMA.P_mo_225490.bdHom r n (traceFree A) := by
    unfold traceFree
    rw [hc, map_sub, map_smul, map_one]
    rfl
  rw [key]
  exact NonUnitalStarAlgHom.norm_apply_le _ _
