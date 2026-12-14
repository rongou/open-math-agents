import OMAStatements.S_mo_149073
import Mathlib

open OMA.S_mo_149073

theorem OMA.solution : type_of% @OMA.S_mo_149073.main := by
  intro a b k hb hk
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) := Matrix.linftyOpNormedAlgebra
  set θ : ℝ := (k : ℝ) * Real.pi with hθ
  have hθpos : 0 < θ := mul_pos (Nat.cast_pos.2 hk) Real.pi_pos
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a] with hM
  set J : Matrix (Fin 2) (Fin 2) ℝ := θ⁻¹ • M with hJ
  have hJJ : J * J = -1 := by
    have hk2 : (k : ℝ) ^ 2 * Real.pi ^ 2 = θ ^ 2 := by rw [hθ]; ring
    rw [hJ, hM, hk2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  let f : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ := Complex.lift ⟨J, hJJ⟩
  have hfc : Continuous f := LinearMap.continuous_of_finiteDimensional f.toLinearMap
  have hfI : f Complex.I = J := by simp [f]
  have hMf : M = f ((θ : ℂ) * Complex.I) := by
    have : f ((θ : ℂ) * Complex.I) = θ • J := by
      rw [show ((θ : ℂ) * Complex.I) = (θ : ℝ) • Complex.I by simp [Complex.real_smul]]
      rw [map_smul, hfI]
    rw [this, hJ, smul_smul, mul_inv_cancel₀ hθpos.ne', one_smul]
  have hexp : NormedSpace.exp M = f (NormedSpace.exp ((θ : ℂ) * Complex.I)) := by
    rw [hMf]
    exact (NormedSpace.map_exp f.toRingHom hfc _).symm
  have hc : NormedSpace.exp ((θ : ℂ) * Complex.I) = ((-1 : ℝ) ^ k : ℝ) := by
    rw [← Complex.exp_eq_exp_ℂ, hθ]
    have : ((k * Real.pi : ℝ) : ℂ) * Complex.I = (k : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast; rfl
  rw [hexp, hc]
  simpa [Algebra.algebraMap_eq_smul_one] using f.commutes ((-1 : ℝ) ^ k)
