import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3
import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Sub-conference weighing matrices of orders 24, 32, and 40

Use circulant certificates in the Goethals–Seidel array for the three smallest
remaining orders, then split the larger orders by the parity of `m / 2`.
The Goethals–Seidel proof and its two supporting lemmas are carried over from
@danwahl's parent reduction.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H2_R1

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

private def ternary {m : ℕ} (a : Fin m → ℤ) : Prop :=
  ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1

private def corr {m : ℕ} (a : Fin m → ℤ) : Fin m → ℤ :=
  circulant a *ᵥ (fun i => a (-i))

/-- A certificate checks only the first column of the sum of Gram matrices. -/
private def Valid {m : ℕ} [NeZero m] (w : ℕ) (a b c d : Fin m → ℤ) : Prop :=
  ternary a ∧ ternary b ∧ ternary c ∧ ternary d ∧
  ∀ i, corr a i + corr b i + corr c i + corr d i = if i = 0 then (w : ℤ) else 0

set_option maxHeartbeats 1700000 in
private theorem build {m : ℕ} [NeZero m] {w : ℕ} (a b c d : Fin m → ℤ)
    (h : Valid w a b c d) : ∃ W, IsWeighingMatrix (n := 4*m) w W := by
  obtain ⟨ha,hb,hc,hd,hs⟩ := h
  let R : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if i = -j then 1 else 0
  have rt : Rᵀ = R := by
    ext i j
    have eq : j = -i ↔ i = -j := by
      constructor <;> intro he <;> rw [he, neg_neg]
    simp only [R, transpose_apply, of_apply, eq]
  have mr (X : Matrix (Fin m) (Fin m) ℤ) (i j) : (X * R) i j = X i (-j) := by
    simp [Matrix.mul_apply, R, mul_ite]
  have rm (X : Matrix (Fin m) (Fin m) ℤ) (i j) : (R * X) i j = X (-i) j := by
    change (R * X)ᵀ j i = _
    rw [transpose_mul, rt, mr, transpose_apply]
  have rr : R * R = 1 := by
    ext i j
    rw [mr]
    simp [R, Matrix.one_apply]
  have rev (x : Fin m → ℤ) : R * circulant x = (circulant x)ᵀ * R := by
    ext i j
    rw [rm, mr, transpose_apply, circulant_apply, circulant_apply]
    congr 1
    abel
  have et (x : Fin m → ℤ) (hx : ternary x) (i j) :
      ((circulant x)ᵀ * R) i j = -1 ∨ ((circulant x)ᵀ * R) i j = 0 ∨
      ((circulant x)ᵀ * R) i j = 1 := by
    rw [mr]
    exact hx (-j - i)
  have er (x : Fin m → ℤ) (hx : ternary x) (i j) :
      (circulant x * R) i j = -1 ∨ (circulant x * R) i j = 0 ∨
      (circulant x * R) i j = 1 := by
    rw [mr]
    exact hx (i - -j)
  have ct (x y : Fin m → ℤ) :
      circulant x * (circulant y)ᵀ = (circulant y)ᵀ * circulant x := by
    rw [transpose_circulant, circulant_mul_comm]
  have gram (x : Fin m → ℤ) : circulant x * (circulant x)ᵀ = circulant (corr x) := by
    rw [transpose_circulant]
    exact circulant_mul _ _
  refine goethals_seidel (circulant a) (circulant b) (circulant c) (circulant d) R
    (fun i j => ha (i-j)) (er b hb) (er c hc) (er d hd) (et b hb) (et c hc) (et d hd)
    rt rr (rev a) (rev b) (rev c) (rev d)
    (circulant_mul_comm a b) (circulant_mul_comm a c) (circulant_mul_comm a d)
    (circulant_mul_comm b c) (circulant_mul_comm b d) (circulant_mul_comm c d)
    (ct a b) (ct a c) (ct a d) (ct b c) (ct b d) (ct c d)
    (ct b b).symm (ct c c).symm (ct d d).symm ?_
  rw [gram, gram, gram, gram, ← circulant_add, ← circulant_add, ← circulant_add]
  ext i j
  simp only [circulant_apply, Pi.add_apply, hs, sub_eq_zero, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w6_13 : ∃ W, IsWeighingMatrix (n := 4*6) 13 W := by
  apply build (m := 6) (w := 13)
    ![1, 0, 0, -1, -1, -1]
    ![1, -1, 0, -1, -1, -1]
    ![0, 0, 0, 0, 0, 0]
    ![1, 0, 0, 1, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w6_15 : ∃ W, IsWeighingMatrix (n := 4*6) 15 W := by
  apply build (m := 6) (w := 15)
    ![1, 0, 0, -1, -1, -1]
    ![1, 0, -1, -1, -1, -1]
    ![1, -1, 0, 0, 0, -1]
    ![1, 0, -1, 0, 0, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w6_17 : ∃ W, IsWeighingMatrix (n := 4*6) 17 W := by
  apply build (m := 6) (w := 17)
    ![1, -1, 0, -1, -1, -1]
    ![1, 1, -1, -1, -1, -1]
    ![1, 0, 0, 0, 0, -1]
    ![1, -1, 0, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w6_19 : ∃ W, IsWeighingMatrix (n := 4*6) 19 W := by
  apply build (m := 6) (w := 19)
    ![1, 0, -1, -1, -1, -1]
    ![1, 0, -1, -1, -1, -1]
    ![1, 0, 1, -1, 0, -1]
    ![1, 0, -1, 1, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w6_21 : ∃ W, IsWeighingMatrix (n := 4*6) 21 W := by
  apply build (m := 6) (w := 21)
    ![1, 1, -1, -1, -1, -1]
    ![1, -1, -1, -1, -1, -1]
    ![1, 0, 1, -1, 0, -1]
    ![1, 0, -1, 1, -1, -1]
  unfold Valid ternary
  decide +kernel

private theorem size6 (w : ℕ) (odd : w % 2 = 1) (lo : 4*(6/2) < w) (hi : w < 4*6-1) :
    ∃ W, IsWeighingMatrix (n := 4*6) w W := by
  have casesW : w = 13 ∨ w = 15 ∨ w = 17 ∨ w = 19 ∨ w = 21 := by omega
  rcases casesW with rfl | rfl | rfl | rfl | rfl
  · exact w6_13
  · exact w6_15
  · exact w6_17
  · exact w6_19
  · exact w6_21

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w8_17 : ∃ W, IsWeighingMatrix (n := 4*8) 17 W := by
  apply build (m := 8) (w := 17)
    ![1, 0, 1, -1, 0, -1, -1, -1]
    ![1, 0, -1, 1, -1, -1, -1, -1]
    ![0, 0, 0, 0, 0, 0, 0, 0]
    ![1, 0, -1, 0, 0, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w8_19 : ∃ W, IsWeighingMatrix (n := 4*8) 19 W := by
  apply build (m := 8) (w := 19)
    ![1, -1, 1, 0, -1, -1, -1, -1]
    ![1, 0, 0, 0, -1, -1, -1, -1]
    ![1, 0, -1, 0, 1, 0, -1, 0]
    ![1, -1, 0, 0, 0, 0, 0, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w8_21 : ∃ W, IsWeighingMatrix (n := 4*8) 21 W := by
  apply build (m := 8) (w := 21)
    ![1, 0, 1, 0, -1, -1, -1, -1]
    ![1, -1, 0, 0, -1, -1, -1, -1]
    ![1, -1, 0, 0, 0, 0, 0, -1]
    ![1, 1, -1, 0, 0, 1, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w8_23 : ∃ W, IsWeighingMatrix (n := 4*8) 23 W := by
  apply build (m := 8) (w := 23)
    ![1, -1, 1, 0, -1, -1, -1, -1]
    ![1, 1, -1, 0, -1, -1, -1, -1]
    ![1, 0, 0, -1, 1, 0, -1, -1]
    ![1, -1, 0, 0, 0, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w8_25 : ∃ W, IsWeighingMatrix (n := 4*8) 25 W := by
  apply build (m := 8) (w := 25)
    ![1, 0, 1, -1, -1, -1, -1, -1]
    ![1, -1, 1, -1, -1, -1, -1, -1]
    ![1, 0, -1, 1, 0, 0, 0, -1]
    ![1, 1, -1, 0, 1, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w8_27 : ∃ W, IsWeighingMatrix (n := 4*8) 27 W := by
  apply build (m := 8) (w := 27)
    ![1, -1, 1, -1, -1, -1, -1, -1]
    ![1, 1, 0, -1, -1, -1, -1, -1]
    ![1, 0, -1, 1, -1, 1, -1, -1]
    ![1, 0, -1, 0, 1, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w8_29 : ∃ W, IsWeighingMatrix (n := 4*8) 29 W := by
  apply build (m := 8) (w := 29)
    ![1, 1, -1, 1, -1, -1, -1, -1]
    ![1, -1, 0, -1, -1, -1, -1, -1]
    ![1, 0, 1, -1, 1, 0, -1, -1]
    ![1, 1, -1, 1, 1, -1, -1, -1]
  unfold Valid ternary
  decide +kernel

private theorem size8 (w : ℕ) (odd : w % 2 = 1) (lo : 4*(8/2) < w) (hi : w < 4*8-1) :
    ∃ W, IsWeighingMatrix (n := 4*8) w W := by
  have casesW : w = 17 ∨ w = 19 ∨ w = 21 ∨ w = 23 ∨ w = 25 ∨ w = 27 ∨ w = 29 := by omega
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w8_17
  · exact w8_19
  · exact w8_21
  · exact w8_23
  · exact w8_25
  · exact w8_27
  · exact w8_29

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_21 : ∃ W, IsWeighingMatrix (n := 4*10) 21 W := by
  apply build (m := 10) (w := 21)
    ![1, 1, -1, 1, 0, 0, -1, -1, -1, -1]
    ![1, 0, -1, 0, 0, 0, -1, -1, -1, -1]
    ![1, 0, -1, 0, 0, 0, 0, 0, 0, -1]
    ![1, 0, 0, 0, 0, 0, 1, -1, 0, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_23 : ∃ W, IsWeighingMatrix (n := 4*10) 23 W := by
  apply build (m := 10) (w := 23)
    ![1, 1, -1, 0, 0, 0, -1, -1, -1, -1]
    ![1, 0, 1, -1, 0, 0, -1, -1, -1, -1]
    ![1, -1, 0, 0, 0, 0, -1, 0, 0, -1]
    ![1, 0, 0, 0, 0, -1, 1, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_25 : ∃ W, IsWeighingMatrix (n := 4*10) 25 W := by
  apply build (m := 10) (w := 25)
    ![1, 0, 0, 0, 1, -1, -1, -1, -1, -1]
    ![1, 0, 0, -1, 1, -1, -1, -1, -1, -1]
    ![1, 0, 0, -1, 0, 1, 0, 0, -1, 0]
    ![1, 0, -1, 1, -1, 0, 1, 0, 0, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_27 : ∃ W, IsWeighingMatrix (n := 4*10) 27 W := by
  apply build (m := 10) (w := 27)
    ![1, 1, 0, -1, 1, -1, -1, -1, -1, -1]
    ![1, 0, 0, -1, 1, -1, -1, -1, -1, -1]
    ![1, 0, 0, 0, -1, 1, 0, -1, 0, -1]
    ![1, 0, 0, 0, -1, 0, 0, 1, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_29 : ∃ W, IsWeighingMatrix (n := 4*10) 29 W := by
  apply build (m := 10) (w := 29)
    ![1, 1, 0, -1, 1, -1, -1, -1, -1, -1]
    ![1, 0, -1, 1, 0, -1, -1, -1, -1, -1]
    ![1, -1, 0, 0, -1, 1, 0, -1, 0, -1]
    ![1, 0, 1, -1, 0, 0, 1, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_31 : ∃ W, IsWeighingMatrix (n := 4*10) 31 W := by
  apply build (m := 10) (w := 31)
    ![1, 1, -1, 0, 1, -1, -1, -1, -1, -1]
    ![1, 0, 1, -1, 1, -1, -1, -1, -1, -1]
    ![1, -1, 1, -1, -1, 1, 0, 0, -1, -1]
    ![1, 0, -1, -1, 0, 0, 0, 0, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_33 : ∃ W, IsWeighingMatrix (n := 4*10) 33 W := by
  apply build (m := 10) (w := 33)
    ![1, 0, 1, -1, 0, -1, -1, -1, -1, -1]
    ![1, 0, 1, -1, 0, -1, -1, -1, -1, -1]
    ![1, 0, 1, -1, -1, 1, 0, 1, -1, -1]
    ![1, 1, -1, -1, 1, 0, -1, 1, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_35 : ∃ W, IsWeighingMatrix (n := 4*10) 35 W := by
  apply build (m := 10) (w := 35)
    ![1, 1, 1, -1, 0, -1, -1, -1, -1, -1]
    ![1, -1, 1, -1, 0, -1, -1, -1, -1, -1]
    ![1, 0, 1, -1, -1, 1, 0, 1, -1, -1]
    ![1, 1, -1, -1, 1, 0, -1, 1, -1, -1]
  unfold Valid ternary
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem w10_37 : ∃ W, IsWeighingMatrix (n := 4*10) 37 W := by
  apply build (m := 10) (w := 37)
    ![1, 1, -1, -1, 1, -1, -1, -1, -1, -1]
    ![1, 1, -1, 1, -1, -1, -1, -1, -1, -1]
    ![1, 1, 0, -1, 1, -1, 1, -1, -1, -1]
    ![1, 0, -1, 1, -1, 1, 0, -1, -1, -1]
  unfold Valid ternary
  decide +kernel

private theorem size10 (w : ℕ) (odd : w % 2 = 1) (lo : 4*(10/2) < w) (hi : w < 4*10-1) :
    ∃ W, IsWeighingMatrix (n := 4*10) w W := by
  have casesW : w = 21 ∨ w = 23 ∨ w = 25 ∨ w = 27 ∨ w = 29 ∨ w = 31 ∨ w = 33 ∨ w = 35 ∨ w = 37 := by omega
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w10_21
  · exact w10_23
  · exact w10_25
  · exact w10_27
  · exact w10_29
  · exact w10_31
  · exact w10_33
  · exact w10_35
  · exact w10_37

def H1 : Prop :=
  ∀ m w : ℕ, 12 ≤ m → m % 4 = 0 → w % 2 = 1 → 2*m < w → w < 4*m-1 →
    ∃ W, IsWeighingMatrix (n := 4*m) w W

def H2 : Prop :=
  ∀ m w : ℕ, 14 ≤ m → m % 4 = 2 → w % 2 = 1 → 2*m < w → w < 4*m-1 →
    ∃ W, IsWeighingMatrix (n := 4*m) w W

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3.H2 := by
  intro four two m w hm even odd lo hi
  by_cases h6 : m = 6
  · subst m
    exact size6 w odd lo hi
  by_cases h8 : m = 8
  · subst m
    exact size8 w odd lo hi
  by_cases h10 : m = 10
  · subst m
    exact size10 w odd lo hi
  by_cases h4 : m % 4 = 0
  · exact four m w (by omega) h4 odd (by omega) hi
  · exact two m w (by omega) (by omega) odd (by omega) hi

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H2_R1
