import OMAStatements.S_mo_128153

open OMA.S_mo_128153

namespace OMA.P_mo_128153

private lemma vec_decomp {n : ℕ} (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    v = ∑ i : Fin n, (v.1 i • (Pi.single i 1, (0 : Fin n → ℝ)) +
      v.2 i • ((0 : Fin n → ℝ), Pi.single i 1)) := by
  ext i
  · simp [Prod.fst_sum, Pi.single_apply]
  · simp [Prod.snd_sum, Pi.single_apply]

end OMA.P_mo_128153

open OMA.S_mo_128153 OMA.P_mo_128153 in
theorem OMA.solution : type_of% @OMA.S_mo_128153.main := by
  intro n H hH z
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [vec_decomp (hamVec H z)]
    rw [map_sum]
    have hterm : ∀ i : Fin n,
        fderiv ℝ H z ((hamVec H z).1 i • (Pi.single i 1, (0 : Fin n → ℝ)) +
          (hamVec H z).2 i • ((0 : Fin n → ℝ), Pi.single i 1)) = 0 := by
      intro i
      rw [map_add, map_smul, map_smul]
      simp only [hamVec, dQ, dP, smul_eq_mul]
      ring
    exact Finset.sum_eq_zero fun i _ => hterm i
  · have hdH : DifferentiableAt ℝ (fderiv ℝ H) z :=
      (hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
    have hterm : ∀ i : Fin n,
        dQ i (fun w => (hamVec H w).1 i) z + dP i (fun w => (hamVec H w).2 i) z = 0 := by
      intro i
      let eQ : (Fin n → ℝ) × (Fin n → ℝ) := (Pi.single i 1, 0)
      let eP : (Fin n → ℝ) × (Fin n → ℝ) := (0, Pi.single i 1)
      have h1 : HasFDerivAt (fun w => fderiv ℝ H w eP)
          ((ContinuousLinearMap.apply ℝ ℝ eP).comp (fderiv ℝ (fderiv ℝ H) z)) z :=
        (ContinuousLinearMap.apply ℝ ℝ eP).hasFDerivAt.comp z hdH.hasFDerivAt
      have h2 : HasFDerivAt (fun w => -fderiv ℝ H w eQ)
          (-((ContinuousLinearMap.apply ℝ ℝ eQ).comp (fderiv ℝ (fderiv ℝ H) z))) z :=
        ((ContinuousLinearMap.apply ℝ ℝ eQ).hasFDerivAt.comp z hdH.hasFDerivAt).neg
      have hdq : dQ i (fun w => (hamVec H w).1 i) z = fderiv ℝ (fderiv ℝ H) z eQ eP := by
        change fderiv ℝ (fun w => fderiv ℝ H w eP) z eQ = _
        rw [h1.fderiv]
        rfl
      have hdp : dP i (fun w => (hamVec H w).2 i) z = -(fderiv ℝ (fderiv ℝ H) z eP eQ) := by
        change fderiv ℝ (fun w => -fderiv ℝ H w eQ) z eP = _
        rw [h2.fderiv]
        rfl
      have hsymm : fderiv ℝ (fderiv ℝ H) z eQ eP = fderiv ℝ (fderiv ℝ H) z eP eQ :=
        (hH.contDiffAt.isSymmSndFDerivAt (by simp)) eQ eP
      rw [hdq, hdp, hsymm, add_neg_cancel]
    exact Finset.sum_eq_zero fun i _ => hterm i
