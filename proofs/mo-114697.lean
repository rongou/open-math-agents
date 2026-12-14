import OMAStatements.S_mo_114697
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_114697

theorem alt_lincomb {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (u : AlternatingMap ℝ V ℝ ι) (x : ι → V) (M : Matrix ι ι ℝ) :
    u (fun i => ∑ l, M i l • x l) = M.det * u x := by
  set f := u.compLinearMap (Fintype.linearCombination ℝ x) with hf
  have h1 : u (fun i => ∑ l, M i l • x l) = f (fun i => M i) := by
    simp [hf, AlternatingMap.compLinearMap_apply, Fintype.linearCombination_apply]
  have h2 := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ ι) f
  rw [h1, h2]
  have h3 : f (Pi.basisFun ℝ ι) = u x := by
    simp [hf, AlternatingMap.compLinearMap_apply, Fintype.linearCombination_apply,
      Pi.single_apply]
  simp only [AlternatingMap.smul_apply, h3, smul_eq_mul]
  rw [Module.Basis.det_apply]
  have : (Pi.basisFun ℝ ι).toMatrix (fun i => M i) = M.transpose := by
    ext i j; simp [Module.Basis.toMatrix_apply]
  rw [this, Matrix.det_transpose, mul_comm]

theorem gram_eq {V : Type} [AddCommGroup V] [Module ℝ V] {k m : ℕ}
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : Fin k → V) (b b' : Fin m → V)
    (C : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hH : ∀ r x, H (v r) x = 0 ∧ H x (v r) = 0)
    (hb : ∀ j, b' j = ∑ r : Fin k, C j r • v r + ∑ s : Fin m, A j s • b s) :
    (Matrix.of fun i j => H (b' i) (b' j)) =
      A * (Matrix.of fun i j => H (b i) (b j)) * A.transpose := by
  have h1 : ∀ r x, H (v r) x = 0 := fun r x => (hH r x).1
  have h2 : ∀ r x, H x (v r) = 0 := fun r x => (hH r x).2
  ext i j
  simp [hb, h1, h2, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

theorem u_eq {V : Type} [AddCommGroup V] [Module ℝ V] {k m : ℕ}
    (u : AlternatingMap ℝ V ℝ (Fin k ⊕ Fin m))
    (v : Fin k → V) (b b' : Fin m → V)
    (C : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hb : ∀ j, b' j = ∑ r : Fin k, C j r • v r + ∑ s : Fin m, A j s • b s) :
    u (Sum.elim v b') = A.det * u (Sum.elim v b) := by
  have he : Sum.elim v b' = fun i => ∑ l, (Matrix.fromBlocks 1 0 C A) i l • (Sum.elim v b) l := by
    funext i
    rcases i with r | j
    · simp [Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Fintype.sum_sum_type, hb]
  rw [he, alt_lincomb, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

end OMA.S_mo_114697

theorem OMA.solution : type_of% @OMA.S_mo_114697.main := by
  intro V _ _ k m u H v b b' C A hH hb hA
  rw [OMA.S_mo_114697.u_eq u v b b' C A hb, OMA.S_mo_114697.gram_eq H v b b' C A hH hb,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have key : Real.sqrt |A.det * Matrix.det (Matrix.of fun i j => H (b i) (b j)) * A.det| =
      |A.det| * Real.sqrt |Matrix.det (Matrix.of fun i j => H (b i) (b j))| := by
    rw [show A.det * Matrix.det (Matrix.of fun i j => H (b i) (b j)) * A.det =
      A.det ^ 2 * Matrix.det (Matrix.of fun i j => H (b i) (b j)) by ring, abs_mul,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have : |A.det| ≠ 0 := abs_ne_zero.mpr hA
  rw [key, abs_mul, mul_div_mul_left _ _ this]
