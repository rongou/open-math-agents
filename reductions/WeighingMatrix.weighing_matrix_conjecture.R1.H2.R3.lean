import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1

/-!
Reduction `WeighingMatrix.weighing_matrix_conjecture.R1.H2.R3` of the even-`m` odd-weight
weighing matrix step (`4 * (m / 2) < w ≤ 4 * m`, `m` even, `w` odd).

Unconditionally proves:
1. Skew-conference doubling: any skew-symmetric `W(n, n - 1)` lifts to a skew-symmetric
   `W(2 * n, 2 * n - 1)`, giving `W(2 ^ k, 2 ^ k - 1)` for all `k ≥ 1` (eliminating all
   `w = 4 * m - 1` whenever `m` is a power of 2).
2. The general Goethals-Seidel array construction for four pairwise-commuting normal `n × n`
   `{-1, 0, 1}`-matrices with an involution `R`.
3. Complete elimination of `m = 0`, `m = 2` (`W(8, 5)` and `W(8, 7)`), and `m = 4`
   (`W(16, 9)`, `W(16, 11)`, `W(16, 13)` via order-4 circulant Goethals-Seidel, and `W(16, 15)`
   via skew-conference doubling), forcing `6 ≤ m` (order `≥ 24`).

Splits the remaining `6 ≤ m` even frontier into conference-weight matrices `w = 4 * m - 1`
with `m` not a power of 2 (`H1`) and strictly sub-conference odd weights
`4 * (m / 2) < w < 4 * m - 1` (`H2`).
-/

-- Reduction WeighingMatrix.weighing_matrix_conjecture.R1.H2.R3 of step WeighingMatrix.weighing_matrix_conjecture.R1.H2
-- Credit: @danwahl

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3

open WeighingMatrix Matrix

private lemma pack {ι : Type} [Fintype ι] [DecidableEq ι] {n w : ℕ}
    (e : Fin n ≃ ι) (M : Matrix ι ι ℤ)
    (entries : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (gram : M * M.transpose = (w : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := n) w W := by
  refine ⟨M.submatrix e e, fun i j => entries (e i) (e j), ?_⟩
  change M.submatrix e e * M.transpose.submatrix e e = _
  rw [submatrix_mul_equiv, gram]
  change (w : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e = _
  rw [submatrix_one_equiv]

private lemma neg_entry {a : ℤ} (h : a = -1 ∨ a = 0 ∨ a = 1) :
    -a = -1 ∨ -a = 0 ∨ -a = 1 := by
  rcases h with rfl | rfl | rfl <;> decide

private lemma skew_conf_double {n : ℕ} (hn : 1 ≤ n)
    (S : Matrix (Fin n) (Fin n) ℤ) (hW : IsWeighingMatrix (n - 1) S) (hskew : Sᵀ = -S) :
    ∃ T : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ,
      IsWeighingMatrix (2 * n - 1) T ∧ Tᵀ = -T := by
  have hdiag : ∀ i : Fin n, S i i = 0 := fun i => by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hskew
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    omega
  have h1S : ∀ i j : Fin n, (1 + S) i j = -1 ∨ (1 + S) i j = 0 ∨ (1 + S) i j = 1 := by
    intro i j
    simp only [Matrix.add_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, hdiag]; decide
    · rw [if_neg hij, zero_add]; exact hW.1 i j
  have hm1S : ∀ i j : Fin n, (-1 + S) i j = -1 ∨ (-1 + S) i j = 0 ∨ (-1 + S) i j = 1 := by
    intro i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, hdiag]; decide
    · rw [if_neg hij, neg_zero, zero_add]; exact hW.1 i j
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
    fromBlocks S (1 + S) (-1 + S) (-S)
  have hM_ent : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := by
    rintro (i | i) (j | j)
    · exact hW.1 i j
    · exact h1S i j
    · exact hm1S i j
    · exact neg_entry (hW.1 i j)
  have hM_skew : Mᵀ = -M := by
    dsimp only [M]
    simp only [fromBlocks_transpose, fromBlocks_neg, transpose_add, transpose_one, transpose_neg, hskew]
    congr 1 <;> abel
  have hSS : S * S = -(((n - 1 : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
    have h := hW.2
    rw [hskew, mul_neg] at h
    have := congrArg Neg.neg h
    simpa only [neg_neg] using this
  have hM_gram : M * Mᵀ = ((2 * n - 1 : ℕ) : ℤ) • 1 := by
    rw [hM_skew, mul_neg]
    dsimp only [M]
    simp only [fromBlocks_multiply, fromBlocks_neg, ← fromBlocks_one, fromBlocks_smul]
    have hcast : ((2 * n - 1 : ℕ) : ℤ) = 1 + 2 * ((n - 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    congr 1
    · simp only [add_mul, mul_add, mul_neg, one_mul, mul_one, hSS]
      module
    · simp only [add_mul, mul_add, mul_neg, one_mul, mul_one]
      abel
    · simp only [add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one]
      abel
    · simp only [add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, hSS]
      module
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finCongr (show 2 * n = n + n by omega)).trans finSumFinEquiv.symm
  refine ⟨M.submatrix e e, ⟨fun i j => hM_ent (e i) (e j), ?_⟩, ?_⟩
  · change M.submatrix e e * M.transpose.submatrix e e = _
    rw [submatrix_mul_equiv, hM_gram]
    change ((2 * n - 1 : ℕ) : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).submatrix e e = _
    rw [submatrix_one_equiv]
  · change M.transpose.submatrix e e = _
    rw [hM_skew]; rfl

private lemma skew_conf_pow_two : ∀ k : ℕ, 1 ≤ k →
    ∃ S : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ,
      IsWeighingMatrix (2 ^ k - 1) S ∧ Sᵀ = -S := by
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst hj
      refine ⟨![![0, 1], ![-1, 0]], ⟨by decide, ?_⟩, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp <;> decide
      · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · obtain ⟨S, hW, hskew⟩ := ih (by omega)
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      obtain ⟨T, hTW, hTskew⟩ := skew_conf_double hpos S hW hskew
      have hpow : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
      have hT : ∃ T' : Matrix (Fin (2 ^ (j + 1))) (Fin (2 ^ (j + 1))) ℤ,
          IsWeighingMatrix (2 ^ (j + 1) - 1) T' ∧ T'ᵀ = -T' := by
        rw [← hpow]; exact ⟨T, hTW, hTskew⟩
      exact hT

private lemma goethals_seidel {n w : ℕ}
    (A B C D R : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (hBR : ∀ i j, (B * R) i j = -1 ∨ (B * R) i j = 0 ∨ (B * R) i j = 1)
    (hCR : ∀ i j, (C * R) i j = -1 ∨ (C * R) i j = 0 ∨ (C * R) i j = 1)
    (hDR : ∀ i j, (D * R) i j = -1 ∨ (D * R) i j = 0 ∨ (D * R) i j = 1)
    (hBtR : ∀ i j, (Bᵀ * R) i j = -1 ∨ (Bᵀ * R) i j = 0 ∨ (Bᵀ * R) i j = 1)
    (hCtR : ∀ i j, (Cᵀ * R) i j = -1 ∨ (Cᵀ * R) i j = 0 ∨ (Cᵀ * R) i j = 1)
    (hDtR : ∀ i j, (Dᵀ * R) i j = -1 ∨ (Dᵀ * R) i j = 0 ∨ (Dᵀ * R) i j = 1)
    (hRt : Rᵀ = R) (hR2 : R * R = 1)
    (hRA : R * A = Aᵀ * R) (hRB : R * B = Bᵀ * R) (hRC : R * C = Cᵀ * R) (hRD : R * D = Dᵀ * R)
    (hAB : A * B = B * A) (hAC : A * C = C * A) (hAD : A * D = D * A)
    (hBC : B * C = C * B) (hBD : B * D = D * B) (hCD : C * D = D * C)
    (hABt : A * Bᵀ = Bᵀ * A) (hACt : A * Cᵀ = Cᵀ * A) (hADt : A * Dᵀ = Dᵀ * A)
    (hBCt : B * Cᵀ = Cᵀ * B) (hBDt : B * Dᵀ = Dᵀ * B) (hCDt : C * Dᵀ = Dᵀ * C)
    (hBtB : Bᵀ * B = B * Bᵀ) (hCtC : Cᵀ * C = C * Cᵀ) (hDtD : Dᵀ * D = D * Dᵀ)
    (hsum : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (w : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := 4 * n) w W := by
  have hRXt : ∀ X : Matrix (Fin n) (Fin n) ℤ, R * X = Xᵀ * R → R * Xᵀ = X * R := fun X hX => by
    calc R * Xᵀ = R * (Xᵀ * 1) := by rw [mul_one]
      _ = R * (Xᵀ * (R * R)) := by rw [hR2]
      _ = R * ((Xᵀ * R) * R) := by rw [Matrix.mul_assoc]
      _ = R * ((R * X) * R) := by rw [← hX]
      _ = (R * R) * X * R := by simp only [Matrix.mul_assoc]
      _ = X * R := by rw [hR2, one_mul]
  have hRAt : R * Aᵀ = A * R := hRXt A hRA
  have hRBt : R * Bᵀ = B * R := hRXt B hRB
  have hRCt : R * Cᵀ = C * R := hRXt C hRC
  have hRDt : R * Dᵀ = D * R := hRXt D hRD
  have hCtD : Cᵀ * D = D * Cᵀ := by
    have h := congrArg Matrix.transpose hCDt; simp only [transpose_mul, transpose_transpose] at h; exact h.symm
  have hCtDt : Cᵀ * Dᵀ = Dᵀ * Cᵀ := by
    have h := congrArg Matrix.transpose hCD; simp only [transpose_mul] at h; exact h.symm
  have hXR_YRt : ∀ X Y : Matrix (Fin n) (Fin n) ℤ, (X * R) * (Y * R)ᵀ = X * Yᵀ := fun X Y => by
    calc (X * R) * (Y * R)ᵀ = X * R * (R * Yᵀ) := by rw [transpose_mul, hRt]
      _ = X * (R * R) * Yᵀ := by simp only [Matrix.mul_assoc]
      _ = X * Yᵀ := by rw [hR2, mul_one]
  let P := fromBlocks A (B * R) (-(B * R)) A
  let Q := fromBlocks (C * R) (D * R) (-(Dᵀ * R)) (Cᵀ * R)
  let S := fromBlocks (-(C * R)) (Dᵀ * R) (-(D * R)) (-(Cᵀ * R))
  let T := fromBlocks A (-(Bᵀ * R)) (Bᵀ * R) A
  let M := fromBlocks P Q S T
  let e : Fin (4 * n) ≃ (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) :=
    (finCongr (show 4 * n = (n + n) + (n + n) by omega)).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm))
  refine pack e M ?_ ?_
  · rintro ((i | i) | (i | i)) ((j | j) | (j | j))
    · exact hA i j
    · exact hBR i j
    · exact hCR i j
    · exact hDR i j
    · exact neg_entry (hBR i j)
    · exact hA i j
    · exact neg_entry (hDtR i j)
    · exact hCtR i j
    · exact neg_entry (hCR i j)
    · exact hDtR i j
    · exact hA i j
    · exact neg_entry (hBtR i j)
    · exact neg_entry (hDR i j)
    · exact neg_entry (hCtR i j)
    · exact hBtR i j
    · exact hA i j
  · have h11 : P * Pᵀ + Q * Qᵀ = (w : ℤ) • 1 := by
      dsimp only [P, Q]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, fromBlocks_smul]
      congr 1
      · rw [hXR_YRt B B, hXR_YRt C C, hXR_YRt D D]
        have : A * Aᵀ + B * Bᵀ + (C * Cᵀ + D * Dᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum]
      · simp only [transpose_neg, mul_neg, hXR_YRt, transpose_transpose]
        have t1 : A * (B * R)ᵀ = B * R * Aᵀ := by
          calc A * (B * R)ᵀ = A * (R * Bᵀ) := by rw [transpose_mul, hRt]
            _ = A * (B * R) := by rw [hRBt]
            _ = (A * B) * R := by rw [Matrix.mul_assoc]
            _ = (B * A) * R := by rw [hAB]
            _ = B * (A * R) := by rw [Matrix.mul_assoc]
            _ = B * (R * Aᵀ) := by rw [← hRAt]
            _ = B * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hCD]; abel
      · simp only [neg_mul, hXR_YRt]
        have t1 : A * (B * R)ᵀ = B * R * Aᵀ := by
          calc A * (B * R)ᵀ = A * (R * Bᵀ) := by rw [transpose_mul, hRt]
            _ = A * (B * R) := by rw [hRBt]
            _ = (A * B) * R := by rw [Matrix.mul_assoc]
            _ = (B * A) * R := by rw [hAB]
            _ = B * (A * R) := by rw [Matrix.mul_assoc]
            _ = B * (R * Aᵀ) := by rw [← hRAt]
            _ = B * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hCtDt]; abel
      · simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXR_YRt, transpose_transpose]
        rw [hDtD, hCtC]
        have : B * Bᵀ + A * Aᵀ + (D * Dᵀ + C * Cᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum]
    have h22 : S * Sᵀ + T * Tᵀ = (w : ℤ) • 1 := by
      dsimp only [S, T]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, fromBlocks_smul]
      congr 1
      · simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXR_YRt, transpose_transpose]
        rw [hDtD, hBtB]
        have : C * Cᵀ + D * Dᵀ + (A * Aᵀ + B * Bᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum]
      · simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXR_YRt, transpose_transpose]
        have t1 : A * (Bᵀ * R)ᵀ = Bᵀ * R * Aᵀ := by
          calc A * (Bᵀ * R)ᵀ = A * (R * B) := by rw [transpose_mul, hRt, transpose_transpose]
            _ = A * (Bᵀ * R) := by rw [hRB]
            _ = (A * Bᵀ) * R := by rw [Matrix.mul_assoc]
            _ = (Bᵀ * A) * R := by rw [hABt]
            _ = Bᵀ * (A * R) := by rw [Matrix.mul_assoc]
            _ = Bᵀ * (R * Aᵀ) := by rw [← hRAt]
            _ = Bᵀ * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hCDt]; abel
      · simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXR_YRt, transpose_transpose]
        have t1 : A * (Bᵀ * R)ᵀ = Bᵀ * R * Aᵀ := by
          calc A * (Bᵀ * R)ᵀ = A * (R * B) := by rw [transpose_mul, hRt, transpose_transpose]
            _ = A * (Bᵀ * R) := by rw [hRB]
            _ = (A * Bᵀ) * R := by rw [Matrix.mul_assoc]
            _ = (Bᵀ * A) * R := by rw [hABt]
            _ = Bᵀ * (A * R) := by rw [Matrix.mul_assoc]
            _ = Bᵀ * (R * Aᵀ) := by rw [← hRAt]
            _ = Bᵀ * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hCtD]; abel
      · simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXR_YRt, transpose_transpose]
        rw [hCtC, hBtB]
        have : D * Dᵀ + C * Cᵀ + (B * Bᵀ + A * Aᵀ) = A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [this, hsum]
    have h12 : P * Sᵀ + Q * Tᵀ = 0 := by
      dsimp only [P, Q, S, T]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero]
      congr 1
      · simp only [transpose_neg, mul_neg, hXR_YRt, transpose_transpose]
        have t1 : A * (C * R)ᵀ = C * R * Aᵀ := by
          calc A * (C * R)ᵀ = A * (R * Cᵀ) := by rw [transpose_mul, hRt]
            _ = A * (C * R) := by rw [hRCt]
            _ = (A * C) * R := by rw [Matrix.mul_assoc]
            _ = (C * A) * R := by rw [hAC]
            _ = C * (A * R) := by rw [Matrix.mul_assoc]
            _ = C * (R * Aᵀ) := by rw [← hRAt]
            _ = C * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hBD]; abel
      · simp only [transpose_neg, mul_neg, hXR_YRt, transpose_transpose]
        have t1 : A * (D * R)ᵀ = D * R * Aᵀ := by
          calc A * (D * R)ᵀ = A * (R * Dᵀ) := by rw [transpose_mul, hRt]
            _ = A * (D * R) := by rw [hRDt]
            _ = (A * D) * R := by rw [Matrix.mul_assoc]
            _ = (D * A) * R := by rw [hAD]
            _ = D * (A * R) := by rw [Matrix.mul_assoc]
            _ = D * (R * Aᵀ) := by rw [← hRAt]
            _ = D * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hBC]; abel
      · simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXR_YRt, transpose_transpose]
        have t1 : A * (Dᵀ * R)ᵀ = Dᵀ * R * Aᵀ := by
          calc A * (Dᵀ * R)ᵀ = A * (R * D) := by rw [transpose_mul, hRt, transpose_transpose]
            _ = A * (Dᵀ * R) := by rw [hRD]
            _ = (A * Dᵀ) * R := by rw [Matrix.mul_assoc]
            _ = (Dᵀ * A) * R := by rw [hADt]
            _ = Dᵀ * (A * R) := by rw [Matrix.mul_assoc]
            _ = Dᵀ * (R * Aᵀ) := by rw [← hRAt]
            _ = Dᵀ * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hBCt]; abel
      · simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXR_YRt, transpose_transpose]
        have t1 : A * (Cᵀ * R)ᵀ = Cᵀ * R * Aᵀ := by
          calc A * (Cᵀ * R)ᵀ = A * (R * C) := by rw [transpose_mul, hRt, transpose_transpose]
            _ = A * (Cᵀ * R) := by rw [hRC]
            _ = (A * Cᵀ) * R := by rw [Matrix.mul_assoc]
            _ = (Cᵀ * A) * R := by rw [hACt]
            _ = Cᵀ * (A * R) := by rw [Matrix.mul_assoc]
            _ = Cᵀ * (R * Aᵀ) := by rw [← hRAt]
            _ = Cᵀ * R * Aᵀ := by rw [Matrix.mul_assoc]
        rw [t1, hBDt]; abel
    have h21 : S * Pᵀ + T * Qᵀ = 0 := by
      have h := congrArg Matrix.transpose h12
      simp only [transpose_add, transpose_mul, transpose_transpose, transpose_zero] at h
      exact h
    dsimp only [M]
    simp only [fromBlocks_transpose, fromBlocks_multiply, h11, h12, h21, h22,
      ← fromBlocks_one, fromBlocks_smul, smul_zero]

private lemma weighing_order_eight_five : ∃ W, IsWeighingMatrix (n := 4 * 2) 5 W := by
  let R : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, -1]]
  let I : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, 1]]
  let S : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![-1, 1]]
  let Z : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 0], ![0, 0]]
  refine goethals_seidel I S S Z R (by decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [S, R] <;> decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [S, R] <;> decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [Z, R] <;> decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [S, R] <;> decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [S, R] <;> decide)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [Z, R] <;> decide)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, I, S, Z] <;> decide

private lemma circ4_props (X Y : Matrix (Fin 4) (Fin 4) ℤ)
    (hX : ∀ i j : Fin 4, X i j = X 0 (j - i)) (hY : ∀ i j : Fin 4, Y i j = Y 0 (j - i)) :
    let R : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]]
    R * X = Xᵀ * R ∧ X * Y = Y * X ∧ X * Yᵀ = Yᵀ * X ∧ Xᵀ * X = X * Xᵀ := by
  intro R
  have hX10 : X 1 0 = X 0 3 := hX 1 0
  have hX11 : X 1 1 = X 0 0 := hX 1 1
  have hX12 : X 1 2 = X 0 1 := hX 1 2
  have hX13 : X 1 3 = X 0 2 := hX 1 3
  have hX20 : X 2 0 = X 0 2 := hX 2 0
  have hX21 : X 2 1 = X 0 3 := hX 2 1
  have hX22 : X 2 2 = X 0 0 := hX 2 2
  have hX23 : X 2 3 = X 0 1 := hX 2 3
  have hX30 : X 3 0 = X 0 1 := hX 3 0
  have hX31 : X 3 1 = X 0 2 := hX 3 1
  have hX32 : X 3 2 = X 0 3 := hX 3 2
  have hX33 : X 3 3 = X 0 0 := hX 3 3
  have hY10 : Y 1 0 = Y 0 3 := hY 1 0
  have hY11 : Y 1 1 = Y 0 0 := hY 1 1
  have hY12 : Y 1 2 = Y 0 1 := hY 1 2
  have hY13 : Y 1 3 = Y 0 2 := hY 1 3
  have hY20 : Y 2 0 = Y 0 2 := hY 2 0
  have hY21 : Y 2 1 = Y 0 3 := hY 2 1
  have hY22 : Y 2 2 = Y 0 0 := hY 2 2
  have hY23 : Y 2 3 = Y 0 1 := hY 2 3
  have hY30 : Y 3 0 = Y 0 1 := hY 3 0
  have hY31 : Y 3 1 = Y 0 2 := hY 3 1
  have hY32 : Y 3 2 = Y 0 3 := hY 3 2
  have hY33 : Y 3 3 = Y 0 0 := hY 3 3
  have h1 : R * X = Xᵀ * R := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, zero_mul, one_mul, mul_zero,
      mul_one, zero_add, add_zero, hX10, hX11, hX12, hX13, hX20, hX21, hX22, hX23, hX30, hX31, hX32, hX33]
  have h2 : X * Y = Y * X := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
        hX10, hX11, hX12, hX13, hX20, hX21, hX22, hX23, hX30, hX31, hX32, hX33,
        hY10, hY11, hY12, hY13, hY20, hY21, hY22, hY23, hY30, hY31, hY32, hY33] <;> ring
  have h3 : X * Yᵀ = Yᵀ * X := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
        hX10, hX11, hX12, hX13, hX20, hX21, hX22, hX23, hX30, hX31, hX32, hX33,
        hY10, hY11, hY12, hY13, hY20, hY21, hY22, hY23, hY30, hY31, hY32, hY33] <;> ring
  have h4 : Xᵀ * X = X * Xᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
        hX10, hX11, hX12, hX13, hX20, hX21, hX22, hX23, hX30, hX31, hX32, hX33] <;> ring
  exact ⟨h1, h2, h3, h4⟩

private lemma gs_circ4 {w : ℕ} (A B C D : Matrix (Fin 4) (Fin 4) ℤ)
    (hAc : ∀ i j : Fin 4, A i j = A 0 (j - i)) (hBc : ∀ i j : Fin 4, B i j = B 0 (j - i))
    (hCc : ∀ i j : Fin 4, C i j = C 0 (j - i)) (hDc : ∀ i j : Fin 4, D i j = D 0 (j - i))
    (hAe : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (hBe : ∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1)
    (hCe : ∀ i j, C i j = -1 ∨ C i j = 0 ∨ C i j = 1)
    (hDe : ∀ i j, D i j = -1 ∨ D i j = 0 ∨ D i j = 1)
    (hsum : ∀ i j : Fin 4, (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) i j =
      ((w : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) i j) :
    ∃ W, IsWeighingMatrix (n := 4 * 4) w W := by
  let R : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]]
  have hXR : ∀ X : Matrix (Fin 4) (Fin 4) ℤ, (∀ i j, X i j = -1 ∨ X i j = 0 ∨ X i j = 1) →
      ∀ i j, (X * R) i j = -1 ∨ (X * R) i j = 0 ∨ (X * R) i j = 1 := by
    intro X hXe i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j <;> simp [R, hXe]
  have hRt : Rᵀ = R := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hR2 : R * R = 1 := by
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [R]
  have pAB := circ4_props A B hAc hBc
  have pAC := circ4_props A C hAc hCc
  have pAD := circ4_props A D hAc hDc
  have pBC := circ4_props B C hBc hCc
  have pBD := circ4_props B D hBc hDc
  have pCD := circ4_props C D hCc hDc
  have pDC := circ4_props D C hDc hCc
  exact goethals_seidel A B C D R hAe
    (hXR B hBe) (hXR C hCe) (hXR D hDe)
    (hXR Bᵀ fun i j => hBe j i) (hXR Cᵀ fun i j => hCe j i) (hXR Dᵀ fun i j => hDe j i)
    hRt hR2 pAB.1 pBC.1 pCD.1 pDC.1
    pAB.2.1 pAC.2.1 pAD.2.1 pBC.2.1 pBD.2.1 pCD.2.1
    pAB.2.2.1 pAC.2.2.1 pAD.2.2.1 pBC.2.2.1 pBD.2.2.1 pCD.2.2.1
    pBC.2.2.2 pCD.2.2.2 pDC.2.2.2 (Matrix.ext hsum)

private lemma weighing_order_sixteen (w : ℕ) (hodd : w % 2 = 1) (hw9 : 9 ≤ w) (hw15 : w ≤ 15) :
    ∃ W, IsWeighingMatrix (n := 4 * 4) w W := by
  let Z : Matrix (Fin 4) (Fin 4) ℤ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let I : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let U : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 1, 1, -1], ![-1, 1, 1, 1], ![1, -1, 1, 1], ![1, 1, -1, 1]]
  let P : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 1, -1, 0], ![0, 1, 1, -1], ![-1, 0, 1, 1], ![1, -1, 0, 1]]
  let Q : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]]
  let X : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]]
  let Y : Matrix (Fin 4) (Fin 4) ℤ := ![![1, -1, 1, 0], ![0, 1, -1, 1], ![1, 0, 1, -1], ![-1, 1, 0, 1]]
  let M : Matrix (Fin 4) (Fin 4) ℤ := ![![1, 1, -1, -1], ![-1, 1, 1, -1], ![-1, -1, 1, 1], ![1, -1, -1, 1]]
  have hw_cases : w = 9 ∨ w = 11 ∨ w = 13 ∨ w = 15 := by omega
  rcases hw_cases with rfl | rfl | rfl | rfl
  · exact gs_circ4 U U I Z (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp [U, I, Z] <;> decide)
  · exact gs_circ4 X Y M I (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp [X, Y, M, I] <;> decide)
  · exact gs_circ4 U U P Q (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp [U, P, Q] <;> decide)
  · obtain ⟨S, hW, _⟩ := skew_conf_pow_two 4 (by omega)
    exact ⟨S, hW⟩

/-- Conference-weight odd weighing matrices `W(4 * m, 4 * m - 1)` for `6 ≤ m` even and `m` not a
power of 2. -/
def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → m % 2 = 0 → (¬ ∃ k : ℕ, m = 2 ^ k) →
    ∃ W, IsWeighingMatrix (n := 4 * m) (4 * m - 1) W

/-- Strictly sub-conference odd weighing matrices `W(4 * m, w)` for `6 ≤ m` even, `w` odd, and
`4 * (m / 2) < w < 4 * m - 1`. -/
def H2 : Prop :=
  ∀ m w : ℕ, 6 ≤ m → m % 2 = 0 → w % 2 = 1 → 4 * (m / 2) < w → w < 4 * m - 1 →
    ∃ W, IsWeighingMatrix (n := 4 * m) w W

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1.H2 := by
  intro h1 h2 m w heven hodd hlo hhi
  by_cases hm0 : m = 0
  · subst hm0; omega
  · by_cases hm2 : m = 2
    · subst hm2
      have hw : w = 5 ∨ w = 7 := by omega
      rcases hw with rfl | rfl
      · exact weighing_order_eight_five
      · obtain ⟨S, hW, _⟩ := skew_conf_pow_two 3 (by omega)
        exact ⟨S, hW⟩
    · by_cases hm4 : m = 4
      · subst hm4
        exact weighing_order_sixteen w hodd (by omega) (by omega)
      · have hm6 : 6 ≤ m := by omega
        by_cases htop : w = 4 * m - 1
        · subst htop
          by_cases hpow : ∃ k : ℕ, m = 2 ^ k
          · obtain ⟨k, rfl⟩ := hpow
            obtain ⟨S, hW, _⟩ := skew_conf_pow_two (k + 2) (by omega)
            have heq : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
            rw [heq]; exact ⟨S, hW⟩
          · exact h1 m hm6 heven hpow
        · exact h2 m w hm6 heven hodd hlo (by omega)

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3
