import OMAStatements.S_mo_301761

-- Problem: GL(2, ℤ) projective action on ℙ¹(ℚ) and SL(2, ℤ) relations (MathOverflow 301761)
-- Upstream: statements/mo-301761.lean (OMA.S_mo_301761.main)
-- Credit: @yhay81

namespace OMA.P_mo_301761

open OMA.S_mo_301761

private def toQ (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  A.val.map (Int.cast : ℤ → ℚ)

private lemma toQ_one : toQ 1 = 1 := by
  ext i j
  simp [toQ, Matrix.one_apply]

private lemma toQ_mul (A B : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    toQ (A * B) = toQ A * toQ B := by
  ext i j
  simp [toQ, Matrix.mul_apply]

private lemma mulVec_ne_zero (A : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    (v : {w : Fin 2 → ℚ // w ≠ 0}) :
    (toQ A).mulVec v.val ≠ 0 := by
  intro h0
  apply v.property
  have h1 : (toQ A⁻¹).mulVec ((toQ A).mulVec v.val) = v.val := by
    rw [Matrix.mulVec_mulVec, ← toQ_mul, inv_mul_cancel, toQ_one, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at h1
  exact h1.symm

private def actFun (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) : P1Q → P1Q :=
  Quotient.lift
    (fun v => Quotient.mk ratProjSetoid ⟨(toQ A).mulVec v.val, mulVec_ne_zero A v⟩)
    (fun u v ⟨c, hc, huv⟩ => by
      apply Quotient.sound
      refine ⟨c, hc, ?_⟩
      change (toQ A).mulVec u.val = c • (toQ A).mulVec v.val
      rw [huv, Matrix.mulVec_smul])

private lemma actFun_one (p : P1Q) : actFun 1 p = p := by
  induction p using Quotient.inductionOn with
  | h v =>
    apply Quotient.sound
    refine ⟨1, one_ne_zero, ?_⟩
    simp [toQ_one]

private lemma actFun_mul (A B : Matrix.GeneralLinearGroup (Fin 2) ℤ) (p : P1Q) :
    actFun (A * B) p = actFun A (actFun B p) := by
  induction p using Quotient.inductionOn with
  | h v =>
    apply Quotient.sound
    refine ⟨1, one_ne_zero, ?_⟩
    simp [toQ_mul, Matrix.mulVec_mulVec]

private def actPerm (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Equiv.Perm P1Q where
  toFun := actFun A
  invFun := actFun A⁻¹
  left_inv p := by rw [← actFun_mul, inv_mul_cancel, actFun_one]
  right_inv p := by rw [← actFun_mul, mul_inv_cancel, actFun_one]

private def actHom : Matrix.GeneralLinearGroup (Fin 2) ℤ →* Equiv.Perm P1Q where
  toFun := actPerm
  map_one' := by
    ext p
    exact actFun_one p
  map_mul' A B := by
    ext p
    exact actFun_mul A B p

private lemma actHom_neg_one : actHom (-1) = 1 := by
  ext p
  induction p using Quotient.inductionOn with
  | h v =>
    apply Quotient.sound
    refine ⟨-1, by norm_num, ?_⟩
    have hneg : toQ (-1 : Matrix.GeneralLinearGroup (Fin 2) ℤ) = -(1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext i j
      simp [toQ, Matrix.one_apply]
    change (toQ (-1)).mulVec v.val = (-1 : ℚ) • v.val
    rw [hneg, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]

end OMA.P_mo_301761

theorem OMA.solution : type_of% @OMA.S_mo_301761.main := by
  refine ⟨?_, ?_, OMA.P_mo_301761.actHom, OMA.P_mo_301761.actHom_neg_one, fun A v hv => rfl⟩
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> decide
