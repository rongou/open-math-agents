import OMAStatements.S_mo_163659

open OMA.S_mo_163659

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  intro n A hA x C
  have hInv : A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]
  have hminors : entrySquares A⁻¹ = minorSquares A := by
    rw [hInv]
    unfold entrySquares minorSquares
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, mul_pow, ← pow_mul]
    rw [Nat.mul_comm, pow_mul, neg_one_sq, one_pow, one_mul]
  have he : 0 ≤ entrySquares A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ minorSquares A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs (u : ℝ) (hu : 0 ≤ u) : Real.sqrt u < x ↔ 0 < x ∧ u < x^2 := by
    constructor
    · intro h
      have hx : 0 < x := (Real.sqrt_nonneg u).trans_lt h
      exact ⟨hx, (Real.sqrt_lt hu hx.le).mp h⟩
    · rintro ⟨hx, h⟩
      exact (Real.sqrt_lt hu hx.le).mpr h
  unfold frobeniusNorm
  rw [hminors]
  constructor
  · rw [hs _ he, hs _ hm, max_lt_iff]
    tauto
  · rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt he]