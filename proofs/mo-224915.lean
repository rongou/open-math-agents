import OMAStatements.S_mo_224915
import Mathlib

open OMA.S_mo_224915


open Matrix

lemma upper_of_mul {r : ℕ} (X T T' : Matrix (Fin r) (Fin r) ℝ) (hT : T.BlockTriangular id)
    (hT' : T'.BlockTriangular id) (hdet : IsUnit T.det) (h : X * T = T') :
    X.BlockTriangular id := by
  let _ : Invertible T := Matrix.invertibleOfIsUnitDet T hdet
  have hX : X = T' * T⁻¹ := by
    rw [← h, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  rw [hX]
  exact hT'.mul (Matrix.blockTriangular_inv_of_blockTriangular hT)

theorem OMA.solution : type_of% @OMA.S_mo_224915.main := by
  intro n r A _ _ hrank Q Q' R R' hQ hQ' hA hA' hR hR'
  have hr : r ≤ n := hrank ▸ Matrix.rank_le_width A
  set e : Fin r → Fin n := Fin.castLE hr with he
  set R₁ : Matrix (Fin r) (Fin r) ℝ := R.submatrix id e with hR₁
  set R₁' : Matrix (Fin r) (Fin r) ℝ := R'.submatrix id e with hR₁'
  have tri : ∀ S : Matrix (Fin r) (Fin n) ℝ, UpperPosDiag S → (S.submatrix id e).BlockTriangular id := by
    intro S hS i j hij
    exact hS.1 i (e j) (by simpa [he] using hij)
  have dpos : ∀ S : Matrix (Fin r) (Fin n) ℝ, UpperPosDiag S → ∀ i, 0 < (S.submatrix id e) i i := by
    intro S hS i
    exact hS.2 i (e i) (by simp [he])
  have hdet : ∀ S : Matrix (Fin r) (Fin n) ℝ, UpperPosDiag S → IsUnit (S.submatrix id e).det := by
    intro S hS
    rw [Matrix.det_of_isUpperTriangular (tri S hS)]
    exact (Finset.prod_pos (fun i _ => dpos S hS i)).ne'.isUnit
  set N : Matrix (Fin r) (Fin r) ℝ := Q'ᵀ * Q with hN
  have hNR : N * R = R' := by
    rw [hN, Matrix.mul_assoc, ← hA, hA', ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have hNtR : Nᵀ * R' = R := by
    rw [hN, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← hA', hA,
      ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have sub : ∀ (X : Matrix (Fin r) (Fin r) ℝ) (S : Matrix (Fin r) (Fin n) ℝ),
      (X * S).submatrix id e = X * S.submatrix id e := by
    intro X S
    ext i j
    simp [Matrix.mul_apply]
  have h1 : N * R₁ = R₁' := by rw [hR₁, hR₁', ← sub, hNR]
  have h2 : Nᵀ * R₁' = R₁ := by rw [hR₁, hR₁', ← sub, hNtR]
  have hNu := upper_of_mul N R₁ R₁' (tri R hR) (tri R' hR') (hdet R hR) h1
  have hNl := upper_of_mul Nᵀ R₁' R₁ (tri R' hR') (tri R hR) (hdet R' hR') h2
  have hdiag : ∀ i j, i ≠ j → N i j = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · have := hNl (show id i < id j from h)
      simpa using this
    · exact hNu (show id j < id i from h)
  have hmulDiag : ∀ (M : Matrix (Fin r) (Fin r) ℝ) i, (N * M) i i = N i i * M i i := by
    intro M i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hk
      rw [hdiag i k (Ne.symm hk), zero_mul]
    · simp
  have hNpos : ∀ i, 0 < N i i := by
    intro i
    have e1 := congrFun (congrFun h1 i) i
    rw [hmulDiag] at e1
    have p1 := dpos R hR i
    have p2 := dpos R' hR' i
    rw [← hR₁] at p1
    rw [← hR₁', ← e1] at p2
    exact pos_of_mul_pos_left p2 p1.le
  have hNN : Nᵀ * N = 1 := by
    let _ : Invertible R₁ := Matrix.invertibleOfIsUnitDet R₁ (hdet R hR)
    have : Nᵀ * N * R₁ = R₁ := by rw [Matrix.mul_assoc, h1, h2]
    calc Nᵀ * N = Nᵀ * N * R₁ * R₁⁻¹ := by
          rw [Matrix.mul_assoc (Nᵀ * N), Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = 1 := by rw [this, Matrix.mul_inv_of_invertible]
  have hN1 : N = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have e1 := congrFun (congrFun hNN i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at e1
      · simp only [Matrix.transpose_apply, Matrix.one_apply_eq] at e1
        have hp := hNpos i
        simp only [Matrix.one_apply_eq]
        nlinarith
      · intro k _ hk
        simp [hdiag k i hk]
      · simp
    · rw [hdiag i j hij, Matrix.one_apply_ne hij]
  have hRR : R = R' := by rw [← hNR, hN1, Matrix.one_mul]
  refine ⟨?_, hRR⟩
  let _ : Invertible R₁ := Matrix.invertibleOfIsUnitDet R₁ (hdet R hR)
  have hQR : Q * R = Q' * R := by rw [← hA, hA', hRR]
  have hsub2 : ∀ (X : Matrix (Fin n) (Fin r) ℝ), (X * R).submatrix id e = X * R₁ := by
    intro X
    ext i j
    simp [Matrix.mul_apply, hR₁]
  have hQR1 : Q * R₁ = Q' * R₁ := by rw [← hsub2, ← hsub2, hQR]
  calc Q = Q * R₁ * R₁⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    _ = Q' * R₁ * R₁⁻¹ := by rw [hQR1]
    _ = Q' := by rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]

