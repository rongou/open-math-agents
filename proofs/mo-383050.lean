import OMAStatements.S_mo_383050
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Real.Basic

open OMA.S_mo_383050

private lemma blockPerm_one (k : ℕ) : blockPerm (k := k) 1 = LinearMap.id := by
  ext v p
  rfl

private lemma blockPerm_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    blockPerm (σ * τ) = (blockPerm σ).comp (blockPerm τ) := by
  ext v p
  simp [blockPerm, mul_inv_rev]

private lemma sign_prodCongr_fin2 {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (Equiv.prodCongr σ (Equiv.refl (Fin 2))) = 1 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : Equiv.prodCongr (1 : Equiv.Perm (Fin k)) (Equiv.refl (Fin 2)) = 1 := by
      ext ⟨i, j⟩ <;> rfl
    rw [h1, map_one]
  | swap_mul f x y hxy ih =>
    have hmul : Equiv.prodCongr (Equiv.swap x y * f) (Equiv.refl (Fin 2)) =
        Equiv.prodCongr (Equiv.swap x y) (Equiv.refl (Fin 2)) *
        Equiv.prodCongr f (Equiv.refl (Fin 2)) := by
      ext ⟨i, j⟩ <;> rfl
    rw [hmul, map_mul, ih, mul_one]
    have hswap : Equiv.prodCongr (Equiv.swap x y) (Equiv.refl (Fin 2)) =
        Equiv.swap (x, (0 : Fin 2)) (y, (0 : Fin 2)) *
        Equiv.swap (x, (1 : Fin 2)) (y, (1 : Fin 2)) := by
      apply Equiv.ext
      rintro ⟨i, j⟩
      fin_cases j <;>
        simp [Equiv.swap_apply_def, Fin.isValue] <;>
        split_ifs <;> simp_all
    rw [hswap, map_mul,
      Equiv.Perm.sign_swap (fun h => hxy (congrArg Prod.fst h)),
      Equiv.Perm.sign_swap (fun h => hxy (congrArg Prod.fst h))]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_383050.main := by
  intro k
  refine ⟨blockPerm_one k, blockPerm_mul, fun σ => ?_⟩
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin k × Fin 2))]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin k × Fin 2)) (Pi.basisFun ℝ (Fin k × Fin 2))
      (blockPerm σ) =
      (1 : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ).submatrix
        (Equiv.prodCongr σ⁻¹ (Equiv.refl (Fin 2))) id := by
    ext ⟨i, j⟩ q
    simp [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, blockPerm,
      Matrix.submatrix_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hmat, Matrix.det_permute, Matrix.det_one, sign_prodCongr_fin2 σ⁻¹]
  simp
