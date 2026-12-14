import OMAStatements.S_mo_372216
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.P_mo_372216

open Matrix

private lemma hasDerivAt_det_at_one {n : ℕ}
    (J : ℝ → Matrix (Fin n) (Fin n) ℝ) (DZ : Matrix (Fin n) (Fin n) ℝ)
    (hJ0 : J 0 = 1) (hJ' : ∀ i j : Fin n, HasDerivAt (fun t => J t i j) (DZ i j) 0) :
    HasDerivAt (fun t => (J t).det) (Matrix.trace DZ) 0 := by
  have hdet_eq : (fun t => (J t).det) =
      fun t => ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, J t (τ i) i := by
    ext t
    rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hterm : ∀ τ : Equiv.Perm (Fin n),
      HasDerivAt (fun t => ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, J t (τ i) i)
        (((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, J 0 (τ j) j) * DZ (τ i) i) 0 := by
    intro τ
    have hprod : HasDerivAt (fun t => ∏ i : Fin n, J t (τ i) i)
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, J 0 (τ j) j) * DZ (τ i) i) 0 := by
      have hp := HasDerivAt.finsetProd (u := Finset.univ)
        (f := fun i t => J t (τ i) i) (f' := fun i => DZ (τ i) i) (x := 0)
        (fun i _ => hJ' (τ i) i)
      have hfun : (∏ i : Fin n, fun t => J t (τ i) i) = fun t => ∏ i : Fin n, J t (τ i) i := by
        ext t; simp [Finset.prod_apply]
      rw [hfun] at hp
      simpa [mul_comm] using hp
    exact hprod.const_mul ((Equiv.Perm.sign τ : ℤ) : ℝ)
  have hsum : HasDerivAt
      (fun t => ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin n, J t (τ i) i)
      (∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, J 0 (τ j) j) * DZ (τ i) i) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun τ _ => hterm τ)
  have hval : (∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, J 0 (τ j) j) * DZ (τ i) i) =
      Matrix.trace DZ := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
        hJ0, Matrix.one_apply_eq, Finset.prod_const_one, Matrix.trace, Matrix.diag]
    · intro τ _ hτ
      have hnotfix : ∃ j₀ : Fin n, τ j₀ ≠ j₀ := by
        by_contra h
        exact hτ (Equiv.ext (fun j => not_ne_iff.mp (not_exists.mp h j)))
      rcases hnotfix with ⟨j₀, hj₀⟩
      have hj₁_ne : τ (τ j₀) ≠ τ j₀ := fun heq => hj₀ (τ.injective heq)
      have hinner : ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, J 0 (τ j) j) * DZ (τ i) i = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hzero_prod : ∏ j ∈ Finset.univ.erase i, J 0 (τ j) j = 0 := by
          by_cases hi : j₀ = i
          · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨by rw [← hi]; exact hj₀, Finset.mem_univ _⟩)
            rw [hJ0, Matrix.one_apply_ne hj₁_ne]
          · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
            rw [hJ0, Matrix.one_apply_ne hj₀]
        rw [hzero_prod, zero_mul]
      rw [hinner, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rwa [hval] at hsum

end OMA.P_mo_372216

theorem OMA.solution : type_of% @OMA.S_mo_372216.main := by
  open Matrix in
  intro n σ φ x dσ J DZ hσx hφ0 hdσ hJ0 hJ'
  have hdet : HasDerivAt (fun t => (J t).det) (Matrix.trace DZ) 0 :=
    OMA.P_mo_372216.hasDerivAt_det_at_one J DZ hJ0 hJ'
  have hratio : HasDerivAt (fun t => σ (φ t) / σ x) (dσ / σ x) 0 := by
    have h1 := hdσ.mul_const (σ x)⁻¹
    simpa [div_eq_mul_inv] using h1
  have hprod := hratio.mul hdet
  have hval : (dσ / σ x) * (J 0).det + (σ (φ 0) / σ x) * Matrix.trace DZ =
      (dσ + σ x * Matrix.trace DZ) / σ x := by
    rw [hJ0, Matrix.det_one, hφ0, div_self hσx]
    field_simp [hσx]
  rwa [hval] at hprod
