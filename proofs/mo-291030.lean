import OMAStatements.S_mo_291030
import Mathlib

open OMA.S_mo_291030

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp_even A B hA hB
  have habs : ∀ r : ℝ, |r| ^ p = r ^ p := by
    rcases hp_even with ⟨k, rfl⟩
    intro r
    rw [← two_mul, pow_mul, sq_abs, ← pow_mul]
  have heval : ∀ (M : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin d → ℝ),
      MvPolynomial.eval v (normForm p M) = ∑ i : Fin n, (M v i) ^ p := by
    intro M v
    simp only [normForm, map_sum, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => congrArg (· ^ p) ?_
    have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range A := LinearEquiv.ofInjective A hA
  let eB : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range B := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(eA.trans e).trans eB.symm, ?_⟩
    apply MvPolynomial.funext
    intro v
    rw [heval, heval]
    have hBT : (B.comp ((eA.trans e).trans eB.symm).toLinearMap) v = (e (eA v) : Fin n → ℝ) := by
      change (eB (eB.symm (e (eA v))) : Fin n → ℝ) = _
      rw [eB.apply_symm_apply]
    rw [hBT]
    have hev := he (eA v)
    simp only [habs] at hev
    exact hev.symm
  · rintro ⟨T, hT⟩
    refine ⟨(eA.symm.trans T).trans eB, ?_⟩
    intro x
    let v : Fin d → ℝ := eA.symm x
    have hx : (x : Fin n → ℝ) = A v := by
      change (x : Fin n → ℝ) = (eA (eA.symm x) : Fin n → ℝ)
      rw [eA.apply_symm_apply]
    have hex : (((eA.symm.trans T).trans eB) x : Fin n → ℝ) = (B.comp T.toLinearMap) v := rfl
    simp only [habs, hx, hex]
    rw [← heval, ← heval, hT]
