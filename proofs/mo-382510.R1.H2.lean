import OMAReductions.R_mo_382510_R1

-- Step mo-382510.R1.H2: hypothesis H2 of reduction mo-382510.R1
-- Credit: @MatEE404
-- H2 := if D * D = 0, D * S + S * D = P (P the diagonal projection onto the sector p) and
-- D * P = D, then 2 * rank D = card p.
-- Proof: P * D = D * S * D = D * P = D, so the range of D lies in the range W of P.
-- Restrict D to W: its range is the range of D (as D = D * P), and its kernel is the
-- range of D (w in W with D w = 0 gives w = P w = D (S w)). Rank-nullity on W finishes.

open Matrix

lemma OMA_mo382510_H2_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    (D S P : Matrix ι ι ℚ) (hDD : D * D = 0) (hS : D * S + S * D = P) (hDP : D * P = D)
    (hPP : P * P = P) : 2 * D.rank = P.rank := by
  have hPD : P * D = D := by
    have h1 : P * D = D * S * D := by
      rw [← hS, Matrix.add_mul, Matrix.mul_assoc S, hDD, Matrix.mul_zero, add_zero]
    have h2 : D * P = D * S * D := by
      rw [← hS, Matrix.mul_add, ← Matrix.mul_assoc D D, hDD, Matrix.zero_mul, zero_add,
        Matrix.mul_assoc]
    rw [h1, ← h2, hDP]
  set W := LinearMap.range P.mulVecLin with hW
  set f := D.mulVecLin.domRestrict W with hf
  have hrange : LinearMap.range f = LinearMap.range D.mulVecLin := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      exact ⟨w.1, rfl⟩
    · rintro y ⟨x, rfl⟩
      refine ⟨⟨P *ᵥ x, ⟨x, rfl⟩⟩, ?_⟩
      simp only [hf, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hDP]
  have hker : (LinearMap.ker f).map W.subtype = LinearMap.range D.mulVecLin := by
    apply le_antisymm
    · rintro y ⟨⟨w, ⟨x, hx⟩⟩, hk, rfl⟩
      have hk' : D *ᵥ w = 0 := by
        simpa [hf, LinearMap.domRestrict_apply] using hk
      have hx' : P *ᵥ x = w := by simpa using hx
      refine ⟨S *ᵥ w, ?_⟩
      have hPw : P *ᵥ w = w := by
        rw [← hx', Matrix.mulVec_mulVec, hPP]
      simp only [Matrix.mulVecLin_apply, Submodule.subtype_apply]
      calc D *ᵥ (S *ᵥ w) = D *ᵥ (S *ᵥ w) + S *ᵥ (D *ᵥ w) := by rw [hk', Matrix.mulVec_zero, add_zero]
        _ = (D * S + S * D) *ᵥ w := by
          rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = w := by rw [hS, hPw]
    · rintro y ⟨x, rfl⟩
      have hmem : D *ᵥ x ∈ W := ⟨D *ᵥ x, by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPD]⟩
      refine ⟨⟨D *ᵥ x, hmem⟩, ?_, rfl⟩
      show D *ᵥ (D *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec, hDD, Matrix.zero_mulVec]
  have hkerdim : Module.finrank ℚ (LinearMap.ker f) = D.rank := by
    rw [Matrix.rank, ← hker]
    exact (Submodule.equivMapOfInjective _ W.injective_subtype _).finrank_eq
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, hkerdim] at hrn
  have hPr : P.rank = Module.finrank ℚ W := rfl
  have hDr : Module.finrank ℚ (LinearMap.range D.mulVecLin) = D.rank := rfl
  rw [hDr] at hrn
  rw [hPr, ← hrn]
  ring

theorem OMA.solution : OMA.R_mo_382510_R1.H2 := by
  intro ι _ _ p _ D S P hDD hS hDP
  have hPP : P * P = P := by
    simp only [P, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  rw [OMA_mo382510_H2_aux D S P hDD hS hDP hPP]
  simp only [P]
  rw [Matrix.rank_diagonal]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  split_ifs with h <;> simp [h]
