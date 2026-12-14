import OMAReductions.R_wpc_mumford_tate_conjecture_R1_H2_R1

-- Step wpc-mumford-tate-conjecture.R1.H2.R1.H2
-- Credit: @Eloitor

open OMA.S_wpc_mumford_tate_conjecture Matrix

namespace OMA

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/wpc-mumford-tate-conjecture.R1.H1.R10.lean#L38-L80 (via LTS Wiki)
-- Express the action as the matrix of the transported real-linear map.
lemma hodgeMatrix_mulVec {g : ℕ}
    (p : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z : ℂ) (x : Fin (2 * g) → ℝ) :
    (hodgeMatrix p z).mulVec x = p.symm (fun a => z * p x a) := by
  exact LinearMap.toMatrix'_mulVec (p.symm.toLinearMap.comp (z • p.toLinearMap)) x

lemma hodge_comm {g : ℕ} (p : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z : ℂ) :
    hodgeMatrix p Complex.I * hodgeMatrix p z = hodgeMatrix p z * hodgeMatrix p Complex.I := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simp only [← mulVec_mulVec, hodgeMatrix_mulVec, LinearEquiv.apply_symm_apply]
  exact congrArg p.symm (funext fun a => mul_left_comm Complex.I z (p x a))

lemma hodge_non_scalar {g : ℕ} (hg : 0 < g)
    (p : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) :
    ¬ ∃ c : ℝ, hodgeMatrix p Complex.I = c • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) := by
  rintro ⟨c, hc⟩
  have h := hodgeMatrix_mulVec p Complex.I (p.symm (fun _ => 1))
  rw [hc, smul_mulVec, one_mulVec, p.apply_symm_apply] at h
  have he := congrArg p h
  rw [map_smul, p.apply_symm_apply, p.apply_symm_apply] at he
  have hi := congrArg Complex.im (congrFun he ⟨0, hg⟩)
  simp [Complex.real_smul] at hi

end OMA

-- Over ℝ the commutant always contains the complex structure, so the
-- negative commutant hypothesis in this branch is impossible.
theorem OMA.solution : OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1.H2 := by
  intro K _ _ _ A _ _ _ _ ℓ _ g hg P h
  exact False.elim (h ⟨hodgeMatrix P.periods Complex.I, fun z _ => OMA.hodge_comm P.periods z,
    OMA.hodge_non_scalar (by omega) P.periods⟩)
