import OMAStatements.S_mo_208911
import Mathlib

-- Problem: mo-208911
-- Upstream: https://mathoverflow.net/questions/208911
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_208911
open OMA.S_mo_208911

theorem emb_0_0 (X : Mat 7) : spinEmb X 0 0 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_0_1 (X : Mat 7) : spinEmb X 0 1 = -X 0 5 + -X 1 4 + -X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_0_2 (X : Mat 7) : spinEmb X 0 2 = -X 0 1 + X 2 6 + -X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_0_3 (X : Mat 7) : spinEmb X 0 3 = -X 0 4 + X 1 5 + -X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_0_4 (X : Mat 7) : spinEmb X 0 4 = X 0 6 + -X 1 2 + -X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_0_5 (X : Mat 7) : spinEmb X 0 5 = -X 1 3 + X 2 4 + -X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_0_6 (X : Mat 7) : spinEmb X 0 6 = X 0 2 + X 1 6 + X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_0_7 (X : Mat 7) : spinEmb X 0 7 = X 0 3 + -X 2 5 + -X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_0 (X : Mat 7) : spinEmb X 1 0 = X 0 5 + X 1 4 + X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_1 (X : Mat 7) : spinEmb X 1 1 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_2 (X : Mat 7) : spinEmb X 1 2 = X 0 4 + -X 1 5 + -X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_3 (X : Mat 7) : spinEmb X 1 3 = -X 0 1 + -X 2 6 + -X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_4 (X : Mat 7) : spinEmb X 1 4 = X 1 3 + -X 2 4 + -X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_5 (X : Mat 7) : spinEmb X 1 5 = -X 0 6 + -X 1 2 + -X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_6 (X : Mat 7) : spinEmb X 1 6 = -X 0 3 + X 2 5 + -X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_1_7 (X : Mat 7) : spinEmb X 1 7 = X 0 2 + -X 1 6 + X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_0 (X : Mat 7) : spinEmb X 2 0 = X 0 1 + -X 2 6 + X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_1 (X : Mat 7) : spinEmb X 2 1 = -X 0 4 + X 1 5 + X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_2 (X : Mat 7) : spinEmb X 2 2 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_3 (X : Mat 7) : spinEmb X 2 3 = X 0 5 + X 1 4 + -X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_4 (X : Mat 7) : spinEmb X 2 4 = -X 0 2 + -X 1 6 + X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_5 (X : Mat 7) : spinEmb X 2 5 = -X 0 3 + -X 2 5 + -X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_6 (X : Mat 7) : spinEmb X 2 6 = X 0 6 + -X 1 2 + X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_2_7 (X : Mat 7) : spinEmb X 2 7 = -X 1 3 + -X 2 4 + X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_0 (X : Mat 7) : spinEmb X 3 0 = X 0 4 + -X 1 5 + X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_1 (X : Mat 7) : spinEmb X 3 1 = X 0 1 + X 2 6 + X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_2 (X : Mat 7) : spinEmb X 3 2 = -X 0 5 + -X 1 4 + X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_3 (X : Mat 7) : spinEmb X 3 3 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_4 (X : Mat 7) : spinEmb X 3 4 = X 0 3 + X 2 5 + -X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_5 (X : Mat 7) : spinEmb X 3 5 = -X 0 2 + X 1 6 + X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_6 (X : Mat 7) : spinEmb X 3 6 = X 1 3 + X 2 4 + X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_3_7 (X : Mat 7) : spinEmb X 3 7 = -X 0 6 + -X 1 2 + X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_0 (X : Mat 7) : spinEmb X 4 0 = -X 0 6 + X 1 2 + X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_1 (X : Mat 7) : spinEmb X 4 1 = -X 1 3 + X 2 4 + X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_2 (X : Mat 7) : spinEmb X 4 2 = X 0 2 + X 1 6 + -X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_3 (X : Mat 7) : spinEmb X 4 3 = -X 0 3 + -X 2 5 + X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_4 (X : Mat 7) : spinEmb X 4 4 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_5 (X : Mat 7) : spinEmb X 4 5 = -X 0 5 + X 1 4 + X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_6 (X : Mat 7) : spinEmb X 4 6 = X 0 1 + -X 2 6 + -X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_4_7 (X : Mat 7) : spinEmb X 4 7 = -X 0 4 + -X 1 5 + -X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_0 (X : Mat 7) : spinEmb X 5 0 = X 1 3 + -X 2 4 + X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_1 (X : Mat 7) : spinEmb X 5 1 = X 0 6 + X 1 2 + X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_2 (X : Mat 7) : spinEmb X 5 2 = X 0 3 + X 2 5 + X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_3 (X : Mat 7) : spinEmb X 5 3 = X 0 2 + -X 1 6 + -X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_4 (X : Mat 7) : spinEmb X 5 4 = X 0 5 + -X 1 4 + -X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_5 (X : Mat 7) : spinEmb X 5 5 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_6 (X : Mat 7) : spinEmb X 5 6 = X 0 4 + X 1 5 + -X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_5_7 (X : Mat 7) : spinEmb X 5 7 = X 0 1 + X 2 6 + -X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_0 (X : Mat 7) : spinEmb X 6 0 = -X 0 2 + -X 1 6 + -X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_1 (X : Mat 7) : spinEmb X 6 1 = X 0 3 + -X 2 5 + X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_2 (X : Mat 7) : spinEmb X 6 2 = -X 0 6 + X 1 2 + -X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_3 (X : Mat 7) : spinEmb X 6 3 = -X 1 3 + -X 2 4 + -X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_4 (X : Mat 7) : spinEmb X 6 4 = -X 0 1 + X 2 6 + X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_5 (X : Mat 7) : spinEmb X 6 5 = -X 0 4 + -X 1 5 + X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_6 (X : Mat 7) : spinEmb X 6 6 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_6_7 (X : Mat 7) : spinEmb X 6 7 = X 0 5 + -X 1 4 + X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_0 (X : Mat 7) : spinEmb X 7 0 = -X 0 3 + X 2 5 + X 4 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_1 (X : Mat 7) : spinEmb X 7 1 = -X 0 2 + X 1 6 + -X 3 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_2 (X : Mat 7) : spinEmb X 7 2 = X 1 3 + X 2 4 + -X 5 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_3 (X : Mat 7) : spinEmb X 7 3 = X 0 6 + X 1 2 + -X 3 4 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_4 (X : Mat 7) : spinEmb X 7 4 = X 0 4 + X 1 5 + X 3 6 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_5 (X : Mat 7) : spinEmb X 7 5 = -X 0 1 + -X 2 6 + X 4 5 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_6 (X : Mat 7) : spinEmb X 7 6 = -X 0 5 + X 1 4 + -X 2 3 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem emb_7_7 (X : Mat 7) : spinEmb X 7 7 = 0 := by
  simp [spinEmb, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]



theorem sum7 (f : Fin 7 → Int) : finSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [finSum, Fin.castSucc]

theorem sum8 (f : Fin 8 → Int) : finSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [finSum, Fin.castSucc]

theorem skew_get {n} {A : Mat n} (h : IsSkew A) (i j : Fin n) : A j i = -A i j :=
  congrFun (congrFun h i) j

theorem skew_diag {n} {A : Mat n} (h : IsSkew A) (i : Fin n) : A i i = 0 := by
  have hh := skew_get h i i
  omega

theorem skew_make {n} {A : Mat n} (h : ∀ i j, A j i = - A i j) : IsSkew A := by
  funext i j
  exact h i j


theorem emb_skew (X : Mat 7) : IsSkew (spinEmb X) := by
  apply skew_make
  intro i j
  fin_cases i
  · fin_cases j
    · change spinEmb X 0 0 = -spinEmb X 0 0
      simp only [emb_0_0]; ring
    · change spinEmb X 1 0 = -spinEmb X 0 1
      simp only [emb_1_0, emb_0_1]; ring
    · change spinEmb X 2 0 = -spinEmb X 0 2
      simp only [emb_2_0, emb_0_2]; ring
    · change spinEmb X 3 0 = -spinEmb X 0 3
      simp only [emb_3_0, emb_0_3]; ring
    · change spinEmb X 4 0 = -spinEmb X 0 4
      simp only [emb_4_0, emb_0_4]; ring
    · change spinEmb X 5 0 = -spinEmb X 0 5
      simp only [emb_5_0, emb_0_5]; ring
    · change spinEmb X 6 0 = -spinEmb X 0 6
      simp only [emb_6_0, emb_0_6]; ring
    · change spinEmb X 7 0 = -spinEmb X 0 7
      simp only [emb_7_0, emb_0_7]; ring
  · fin_cases j
    · change spinEmb X 0 1 = -spinEmb X 1 0
      simp only [emb_0_1, emb_1_0]; ring
    · change spinEmb X 1 1 = -spinEmb X 1 1
      simp only [emb_1_1]; ring
    · change spinEmb X 2 1 = -spinEmb X 1 2
      simp only [emb_2_1, emb_1_2]; ring
    · change spinEmb X 3 1 = -spinEmb X 1 3
      simp only [emb_3_1, emb_1_3]; ring
    · change spinEmb X 4 1 = -spinEmb X 1 4
      simp only [emb_4_1, emb_1_4]; ring
    · change spinEmb X 5 1 = -spinEmb X 1 5
      simp only [emb_5_1, emb_1_5]; ring
    · change spinEmb X 6 1 = -spinEmb X 1 6
      simp only [emb_6_1, emb_1_6]; ring
    · change spinEmb X 7 1 = -spinEmb X 1 7
      simp only [emb_7_1, emb_1_7]; ring
  · fin_cases j
    · change spinEmb X 0 2 = -spinEmb X 2 0
      simp only [emb_0_2, emb_2_0]; ring
    · change spinEmb X 1 2 = -spinEmb X 2 1
      simp only [emb_1_2, emb_2_1]; ring
    · change spinEmb X 2 2 = -spinEmb X 2 2
      simp only [emb_2_2]; ring
    · change spinEmb X 3 2 = -spinEmb X 2 3
      simp only [emb_3_2, emb_2_3]; ring
    · change spinEmb X 4 2 = -spinEmb X 2 4
      simp only [emb_4_2, emb_2_4]; ring
    · change spinEmb X 5 2 = -spinEmb X 2 5
      simp only [emb_5_2, emb_2_5]; ring
    · change spinEmb X 6 2 = -spinEmb X 2 6
      simp only [emb_6_2, emb_2_6]; ring
    · change spinEmb X 7 2 = -spinEmb X 2 7
      simp only [emb_7_2, emb_2_7]; ring
  · fin_cases j
    · change spinEmb X 0 3 = -spinEmb X 3 0
      simp only [emb_0_3, emb_3_0]; ring
    · change spinEmb X 1 3 = -spinEmb X 3 1
      simp only [emb_1_3, emb_3_1]; ring
    · change spinEmb X 2 3 = -spinEmb X 3 2
      simp only [emb_2_3, emb_3_2]; ring
    · change spinEmb X 3 3 = -spinEmb X 3 3
      simp only [emb_3_3]; ring
    · change spinEmb X 4 3 = -spinEmb X 3 4
      simp only [emb_4_3, emb_3_4]; ring
    · change spinEmb X 5 3 = -spinEmb X 3 5
      simp only [emb_5_3, emb_3_5]; ring
    · change spinEmb X 6 3 = -spinEmb X 3 6
      simp only [emb_6_3, emb_3_6]; ring
    · change spinEmb X 7 3 = -spinEmb X 3 7
      simp only [emb_7_3, emb_3_7]; ring
  · fin_cases j
    · change spinEmb X 0 4 = -spinEmb X 4 0
      simp only [emb_0_4, emb_4_0]; ring
    · change spinEmb X 1 4 = -spinEmb X 4 1
      simp only [emb_1_4, emb_4_1]; ring
    · change spinEmb X 2 4 = -spinEmb X 4 2
      simp only [emb_2_4, emb_4_2]; ring
    · change spinEmb X 3 4 = -spinEmb X 4 3
      simp only [emb_3_4, emb_4_3]; ring
    · change spinEmb X 4 4 = -spinEmb X 4 4
      simp only [emb_4_4]; ring
    · change spinEmb X 5 4 = -spinEmb X 4 5
      simp only [emb_5_4, emb_4_5]; ring
    · change spinEmb X 6 4 = -spinEmb X 4 6
      simp only [emb_6_4, emb_4_6]; ring
    · change spinEmb X 7 4 = -spinEmb X 4 7
      simp only [emb_7_4, emb_4_7]; ring
  · fin_cases j
    · change spinEmb X 0 5 = -spinEmb X 5 0
      simp only [emb_0_5, emb_5_0]; ring
    · change spinEmb X 1 5 = -spinEmb X 5 1
      simp only [emb_1_5, emb_5_1]; ring
    · change spinEmb X 2 5 = -spinEmb X 5 2
      simp only [emb_2_5, emb_5_2]; ring
    · change spinEmb X 3 5 = -spinEmb X 5 3
      simp only [emb_3_5, emb_5_3]; ring
    · change spinEmb X 4 5 = -spinEmb X 5 4
      simp only [emb_4_5, emb_5_4]; ring
    · change spinEmb X 5 5 = -spinEmb X 5 5
      simp only [emb_5_5]; ring
    · change spinEmb X 6 5 = -spinEmb X 5 6
      simp only [emb_6_5, emb_5_6]; ring
    · change spinEmb X 7 5 = -spinEmb X 5 7
      simp only [emb_7_5, emb_5_7]; ring
  · fin_cases j
    · change spinEmb X 0 6 = -spinEmb X 6 0
      simp only [emb_0_6, emb_6_0]; ring
    · change spinEmb X 1 6 = -spinEmb X 6 1
      simp only [emb_1_6, emb_6_1]; ring
    · change spinEmb X 2 6 = -spinEmb X 6 2
      simp only [emb_2_6, emb_6_2]; ring
    · change spinEmb X 3 6 = -spinEmb X 6 3
      simp only [emb_3_6, emb_6_3]; ring
    · change spinEmb X 4 6 = -spinEmb X 6 4
      simp only [emb_4_6, emb_6_4]; ring
    · change spinEmb X 5 6 = -spinEmb X 6 5
      simp only [emb_5_6, emb_6_5]; ring
    · change spinEmb X 6 6 = -spinEmb X 6 6
      simp only [emb_6_6]; ring
    · change spinEmb X 7 6 = -spinEmb X 6 7
      simp only [emb_7_6, emb_6_7]; ring
  · fin_cases j
    · change spinEmb X 0 7 = -spinEmb X 7 0
      simp only [emb_0_7, emb_7_0]; ring
    · change spinEmb X 1 7 = -spinEmb X 7 1
      simp only [emb_1_7, emb_7_1]; ring
    · change spinEmb X 2 7 = -spinEmb X 7 2
      simp only [emb_2_7, emb_7_2]; ring
    · change spinEmb X 3 7 = -spinEmb X 7 3
      simp only [emb_3_7, emb_7_3]; ring
    · change spinEmb X 4 7 = -spinEmb X 7 4
      simp only [emb_4_7, emb_7_4]; ring
    · change spinEmb X 5 7 = -spinEmb X 7 5
      simp only [emb_5_7, emb_7_5]; ring
    · change spinEmb X 6 7 = -spinEmb X 7 6
      simp only [emb_6_7, emb_7_6]; ring
    · change spinEmb X 7 7 = -spinEmb X 7 7
      simp only [emb_7_7]; ring

theorem gskew_0 : IsSkew (cliffG 0) := by
  change matTrans (cliffG 0) = matNeg (cliffG 0)
  decide

theorem gsquare_0 : matMul (cliffG 0) (cliffG 0) = matNeg matId := by
  decide

theorem gskew_1 : IsSkew (cliffG 1) := by
  change matTrans (cliffG 1) = matNeg (cliffG 1)
  decide

theorem gsquare_1 : matMul (cliffG 1) (cliffG 1) = matNeg matId := by
  decide

theorem gskew_2 : IsSkew (cliffG 2) := by
  change matTrans (cliffG 2) = matNeg (cliffG 2)
  decide

theorem gsquare_2 : matMul (cliffG 2) (cliffG 2) = matNeg matId := by
  decide

theorem gskew_3 : IsSkew (cliffG 3) := by
  change matTrans (cliffG 3) = matNeg (cliffG 3)
  decide

theorem gsquare_3 : matMul (cliffG 3) (cliffG 3) = matNeg matId := by
  decide

theorem gskew_4 : IsSkew (cliffG 4) := by
  change matTrans (cliffG 4) = matNeg (cliffG 4)
  decide

theorem gsquare_4 : matMul (cliffG 4) (cliffG 4) = matNeg matId := by
  decide

theorem gskew_5 : IsSkew (cliffG 5) := by
  change matTrans (cliffG 5) = matNeg (cliffG 5)
  decide

theorem gsquare_5 : matMul (cliffG 5) (cliffG 5) = matNeg matId := by
  decide

theorem gskew_6 : IsSkew (cliffG 6) := by
  change matTrans (cliffG 6) = matNeg (cliffG 6)
  decide

theorem gsquare_6 : matMul (cliffG 6) (cliffG 6) = matNeg matId := by
  decide

theorem ganti_0_1 : matAdd (matMul (cliffG 0) (cliffG 1)) (matMul (cliffG 1) (cliffG 0)) = matZero := by
  decide

theorem ganti_0_2 : matAdd (matMul (cliffG 0) (cliffG 2)) (matMul (cliffG 2) (cliffG 0)) = matZero := by
  decide

theorem ganti_0_3 : matAdd (matMul (cliffG 0) (cliffG 3)) (matMul (cliffG 3) (cliffG 0)) = matZero := by
  decide

theorem ganti_0_4 : matAdd (matMul (cliffG 0) (cliffG 4)) (matMul (cliffG 4) (cliffG 0)) = matZero := by
  decide

theorem ganti_0_5 : matAdd (matMul (cliffG 0) (cliffG 5)) (matMul (cliffG 5) (cliffG 0)) = matZero := by
  decide

theorem ganti_0_6 : matAdd (matMul (cliffG 0) (cliffG 6)) (matMul (cliffG 6) (cliffG 0)) = matZero := by
  decide

theorem ganti_1_0 : matAdd (matMul (cliffG 1) (cliffG 0)) (matMul (cliffG 0) (cliffG 1)) = matZero := by
  decide

theorem ganti_1_2 : matAdd (matMul (cliffG 1) (cliffG 2)) (matMul (cliffG 2) (cliffG 1)) = matZero := by
  decide

theorem ganti_1_3 : matAdd (matMul (cliffG 1) (cliffG 3)) (matMul (cliffG 3) (cliffG 1)) = matZero := by
  decide

theorem ganti_1_4 : matAdd (matMul (cliffG 1) (cliffG 4)) (matMul (cliffG 4) (cliffG 1)) = matZero := by
  decide

theorem ganti_1_5 : matAdd (matMul (cliffG 1) (cliffG 5)) (matMul (cliffG 5) (cliffG 1)) = matZero := by
  decide

theorem ganti_1_6 : matAdd (matMul (cliffG 1) (cliffG 6)) (matMul (cliffG 6) (cliffG 1)) = matZero := by
  decide

theorem ganti_2_0 : matAdd (matMul (cliffG 2) (cliffG 0)) (matMul (cliffG 0) (cliffG 2)) = matZero := by
  decide

theorem ganti_2_1 : matAdd (matMul (cliffG 2) (cliffG 1)) (matMul (cliffG 1) (cliffG 2)) = matZero := by
  decide

theorem ganti_2_3 : matAdd (matMul (cliffG 2) (cliffG 3)) (matMul (cliffG 3) (cliffG 2)) = matZero := by
  decide

theorem ganti_2_4 : matAdd (matMul (cliffG 2) (cliffG 4)) (matMul (cliffG 4) (cliffG 2)) = matZero := by
  decide

theorem ganti_2_5 : matAdd (matMul (cliffG 2) (cliffG 5)) (matMul (cliffG 5) (cliffG 2)) = matZero := by
  decide

theorem ganti_2_6 : matAdd (matMul (cliffG 2) (cliffG 6)) (matMul (cliffG 6) (cliffG 2)) = matZero := by
  decide

theorem ganti_3_0 : matAdd (matMul (cliffG 3) (cliffG 0)) (matMul (cliffG 0) (cliffG 3)) = matZero := by
  decide

theorem ganti_3_1 : matAdd (matMul (cliffG 3) (cliffG 1)) (matMul (cliffG 1) (cliffG 3)) = matZero := by
  decide

theorem ganti_3_2 : matAdd (matMul (cliffG 3) (cliffG 2)) (matMul (cliffG 2) (cliffG 3)) = matZero := by
  decide

theorem ganti_3_4 : matAdd (matMul (cliffG 3) (cliffG 4)) (matMul (cliffG 4) (cliffG 3)) = matZero := by
  decide

theorem ganti_3_5 : matAdd (matMul (cliffG 3) (cliffG 5)) (matMul (cliffG 5) (cliffG 3)) = matZero := by
  decide

theorem ganti_3_6 : matAdd (matMul (cliffG 3) (cliffG 6)) (matMul (cliffG 6) (cliffG 3)) = matZero := by
  decide

theorem ganti_4_0 : matAdd (matMul (cliffG 4) (cliffG 0)) (matMul (cliffG 0) (cliffG 4)) = matZero := by
  decide

theorem ganti_4_1 : matAdd (matMul (cliffG 4) (cliffG 1)) (matMul (cliffG 1) (cliffG 4)) = matZero := by
  decide

theorem ganti_4_2 : matAdd (matMul (cliffG 4) (cliffG 2)) (matMul (cliffG 2) (cliffG 4)) = matZero := by
  decide

theorem ganti_4_3 : matAdd (matMul (cliffG 4) (cliffG 3)) (matMul (cliffG 3) (cliffG 4)) = matZero := by
  decide

theorem ganti_4_5 : matAdd (matMul (cliffG 4) (cliffG 5)) (matMul (cliffG 5) (cliffG 4)) = matZero := by
  decide

theorem ganti_4_6 : matAdd (matMul (cliffG 4) (cliffG 6)) (matMul (cliffG 6) (cliffG 4)) = matZero := by
  decide

theorem ganti_5_0 : matAdd (matMul (cliffG 5) (cliffG 0)) (matMul (cliffG 0) (cliffG 5)) = matZero := by
  decide

theorem ganti_5_1 : matAdd (matMul (cliffG 5) (cliffG 1)) (matMul (cliffG 1) (cliffG 5)) = matZero := by
  decide

theorem ganti_5_2 : matAdd (matMul (cliffG 5) (cliffG 2)) (matMul (cliffG 2) (cliffG 5)) = matZero := by
  decide

theorem ganti_5_3 : matAdd (matMul (cliffG 5) (cliffG 3)) (matMul (cliffG 3) (cliffG 5)) = matZero := by
  decide

theorem ganti_5_4 : matAdd (matMul (cliffG 5) (cliffG 4)) (matMul (cliffG 4) (cliffG 5)) = matZero := by
  decide

theorem ganti_5_6 : matAdd (matMul (cliffG 5) (cliffG 6)) (matMul (cliffG 6) (cliffG 5)) = matZero := by
  decide

theorem ganti_6_0 : matAdd (matMul (cliffG 6) (cliffG 0)) (matMul (cliffG 0) (cliffG 6)) = matZero := by
  decide

theorem ganti_6_1 : matAdd (matMul (cliffG 6) (cliffG 1)) (matMul (cliffG 1) (cliffG 6)) = matZero := by
  decide

theorem ganti_6_2 : matAdd (matMul (cliffG 6) (cliffG 2)) (matMul (cliffG 2) (cliffG 6)) = matZero := by
  decide

theorem ganti_6_3 : matAdd (matMul (cliffG 6) (cliffG 3)) (matMul (cliffG 3) (cliffG 6)) = matZero := by
  decide

theorem ganti_6_4 : matAdd (matMul (cliffG 6) (cliffG 4)) (matMul (cliffG 4) (cliffG 6)) = matZero := by
  decide

theorem ganti_6_5 : matAdd (matMul (cliffG 6) (cliffG 5)) (matMul (cliffG 5) (cliffG 6)) = matZero := by
  decide

theorem cliff_square : ∀ i : Fin 7, IsSkew (cliffG i) ∧ matMul (cliffG i) (cliffG i) = matNeg matId := by
  intro i
  fin_cases i
  · exact ⟨gskew_0, gsquare_0⟩
  · exact ⟨gskew_1, gsquare_1⟩
  · exact ⟨gskew_2, gsquare_2⟩
  · exact ⟨gskew_3, gsquare_3⟩
  · exact ⟨gskew_4, gsquare_4⟩
  · exact ⟨gskew_5, gsquare_5⟩
  · exact ⟨gskew_6, gsquare_6⟩

theorem cliff_anti : ∀ i j : Fin 7, i ≠ j → matAdd (matMul (cliffG i) (cliffG j)) (matMul (cliffG j) (cliffG i)) = matZero := by
  intro i j
  fin_cases i
  · fin_cases j
    · intro h; exact (h rfl).elim
    · intro _; exact ganti_0_1
    · intro _; exact ganti_0_2
    · intro _; exact ganti_0_3
    · intro _; exact ganti_0_4
    · intro _; exact ganti_0_5
    · intro _; exact ganti_0_6
  · fin_cases j
    · intro _; exact ganti_1_0
    · intro h; exact (h rfl).elim
    · intro _; exact ganti_1_2
    · intro _; exact ganti_1_3
    · intro _; exact ganti_1_4
    · intro _; exact ganti_1_5
    · intro _; exact ganti_1_6
  · fin_cases j
    · intro _; exact ganti_2_0
    · intro _; exact ganti_2_1
    · intro h; exact (h rfl).elim
    · intro _; exact ganti_2_3
    · intro _; exact ganti_2_4
    · intro _; exact ganti_2_5
    · intro _; exact ganti_2_6
  · fin_cases j
    · intro _; exact ganti_3_0
    · intro _; exact ganti_3_1
    · intro _; exact ganti_3_2
    · intro h; exact (h rfl).elim
    · intro _; exact ganti_3_4
    · intro _; exact ganti_3_5
    · intro _; exact ganti_3_6
  · fin_cases j
    · intro _; exact ganti_4_0
    · intro _; exact ganti_4_1
    · intro _; exact ganti_4_2
    · intro _; exact ganti_4_3
    · intro h; exact (h rfl).elim
    · intro _; exact ganti_4_5
    · intro _; exact ganti_4_6
  · fin_cases j
    · intro _; exact ganti_5_0
    · intro _; exact ganti_5_1
    · intro _; exact ganti_5_2
    · intro _; exact ganti_5_3
    · intro _; exact ganti_5_4
    · intro h; exact (h rfl).elim
    · intro _; exact ganti_5_6
  · fin_cases j
    · intro _; exact ganti_6_0
    · intro _; exact ganti_6_1
    · intro _; exact ganti_6_2
    · intro _; exact ganti_6_3
    · intro _; exact ganti_6_4
    · intro _; exact ganti_6_5
    · intro h; exact (h rfl).elim

theorem trg_0 (A : Mat 8) : matTrace (matMul (cliffG 0) A) = -A 5 0 + -A 4 1 + -A 7 2 + -A 6 3 + A 1 4 + A 0 5 + A 3 6 + A 2 7 := by
  simp [matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, Fin.castSucc]

theorem trg_1 (A : Mat 8) : matTrace (matMul (cliffG 1) A) = -A 7 0 + -A 6 1 + A 5 2 + A 4 3 + -A 3 4 + -A 2 5 + A 1 6 + A 0 7 := by
  simp [matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, Fin.castSucc]

theorem trg_2 (A : Mat 8) : matTrace (matMul (cliffG 2) A) = -A 3 0 + -A 2 1 + A 1 2 + A 0 3 + A 7 4 + A 6 5 + -A 5 6 + -A 4 7 := by
  simp [matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem trg_3 (A : Mat 8) : matTrace (matMul (cliffG 3) A) = -A 2 0 + A 3 1 + A 0 2 + -A 1 3 + -A 6 4 + A 7 5 + A 4 6 + -A 5 7 := by
  simp [matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matZ2, Fin.castSucc]

theorem trg_4 (A : Mat 8) : matTrace (matMul (cliffG 4) A) = -A 6 0 + A 7 1 + -A 4 2 + A 5 3 + A 2 4 + -A 3 5 + A 0 6 + -A 1 7 := by
  simp [matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem trg_5 (A : Mat 8) : matTrace (matMul (cliffG 5) A) = -A 4 0 + A 5 1 + A 6 2 + -A 7 3 + A 0 4 + -A 1 5 + -A 2 6 + A 3 7 := by
  simp [matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matZ2, Fin.castSucc]

theorem trg_6 (A : Mat 8) : matTrace (matMul (cliffG 6) A) = -A 1 0 + A 0 1 + -A 3 2 + A 2 3 + -A 5 4 + A 4 5 + -A 7 6 + A 6 7 := by
  simp [matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem proj_0_0 (A : Mat 8) : spinProj A 0 0 = 0 := by
  rfl

theorem proj_0_1 (A : Mat 8) : spinProj A 0 1 = A 2 0 + A 3 1 + -A 0 2 + -A 1 3 + -A 6 4 + -A 7 5 + A 4 6 + A 5 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, Fin.castSucc]

theorem proj_0_2 (A : Mat 8) : spinProj A 0 2 = -A 6 0 + -A 7 1 + A 4 2 + A 5 3 + -A 2 4 + -A 3 5 + A 0 6 + A 1 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_0_3 (A : Mat 8) : spinProj A 0 3 = -A 7 0 + A 6 1 + A 5 2 + -A 4 3 + A 3 4 + -A 2 5 + -A 1 6 + A 0 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_0_4 (A : Mat 8) : spinProj A 0 4 = A 3 0 + -A 2 1 + A 1 2 + -A 0 3 + A 7 4 + -A 6 5 + A 5 6 + -A 4 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_0_5 (A : Mat 8) : spinProj A 0 5 = A 1 0 + -A 0 1 + -A 3 2 + A 2 3 + A 5 4 + -A 4 5 + -A 7 6 + A 6 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_0_6 (A : Mat 8) : spinProj A 0 6 = -A 4 0 + A 5 1 + -A 6 2 + A 7 3 + A 0 4 + -A 1 5 + A 2 6 + -A 3 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, Fin.castSucc]

theorem proj_1_0 (A : Mat 8) : spinProj A 1 0 = -A 2 0 + -A 3 1 + A 0 2 + A 1 3 + A 6 4 + A 7 5 + -A 4 6 + -A 5 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, Fin.castSucc]

theorem proj_1_1 (A : Mat 8) : spinProj A 1 1 = 0 := by
  rfl

theorem proj_1_2 (A : Mat 8) : spinProj A 1 2 = A 4 0 + A 5 1 + A 6 2 + A 7 3 + -A 0 4 + -A 1 5 + -A 2 6 + -A 3 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_1_3 (A : Mat 8) : spinProj A 1 3 = A 5 0 + -A 4 1 + A 7 2 + -A 6 3 + A 1 4 + -A 0 5 + A 3 6 + -A 2 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_1_4 (A : Mat 8) : spinProj A 1 4 = A 1 0 + -A 0 1 + -A 3 2 + A 2 3 + -A 5 4 + A 4 5 + A 7 6 + -A 6 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_1_5 (A : Mat 8) : spinProj A 1 5 = -A 3 0 + A 2 1 + -A 1 2 + A 0 3 + A 7 4 + -A 6 5 + A 5 6 + -A 4 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_1_6 (A : Mat 8) : spinProj A 1 6 = -A 6 0 + A 7 1 + A 4 2 + -A 5 3 + -A 2 4 + A 3 5 + A 0 6 + -A 1 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, Fin.castSucc]

theorem proj_2_0 (A : Mat 8) : spinProj A 2 0 = A 6 0 + A 7 1 + -A 4 2 + -A 5 3 + A 2 4 + A 3 5 + -A 0 6 + -A 1 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_2_1 (A : Mat 8) : spinProj A 2 1 = -A 4 0 + -A 5 1 + -A 6 2 + -A 7 3 + A 0 4 + A 1 5 + A 2 6 + A 3 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_2_2 (A : Mat 8) : spinProj A 2 2 = 0 := by
  rfl

theorem proj_2_3 (A : Mat 8) : spinProj A 2 3 = A 1 0 + -A 0 1 + A 3 2 + -A 2 3 + -A 5 4 + A 4 5 + -A 7 6 + A 6 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_2_4 (A : Mat 8) : spinProj A 2 4 = -A 5 0 + A 4 1 + A 7 2 + -A 6 3 + -A 1 4 + A 0 5 + A 3 6 + -A 2 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_2_5 (A : Mat 8) : spinProj A 2 5 = A 7 0 + -A 6 1 + A 5 2 + -A 4 3 + A 3 4 + -A 2 5 + A 1 6 + -A 0 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_2_6 (A : Mat 8) : spinProj A 2 6 = -A 2 0 + A 3 1 + A 0 2 + -A 1 3 + A 6 4 + -A 7 5 + -A 4 6 + A 5 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_3_0 (A : Mat 8) : spinProj A 3 0 = A 7 0 + -A 6 1 + -A 5 2 + A 4 3 + -A 3 4 + A 2 5 + A 1 6 + -A 0 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_3_1 (A : Mat 8) : spinProj A 3 1 = -A 5 0 + A 4 1 + -A 7 2 + A 6 3 + -A 1 4 + A 0 5 + -A 3 6 + A 2 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_3_2 (A : Mat 8) : spinProj A 3 2 = -A 1 0 + A 0 1 + -A 3 2 + A 2 3 + A 5 4 + -A 4 5 + A 7 6 + -A 6 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_3_3 (A : Mat 8) : spinProj A 3 3 = 0 := by
  rfl

theorem proj_3_4 (A : Mat 8) : spinProj A 3 4 = A 4 0 + A 5 1 + -A 6 2 + -A 7 3 + -A 0 4 + -A 1 5 + A 2 6 + A 3 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_3_5 (A : Mat 8) : spinProj A 3 5 = -A 6 0 + -A 7 1 + -A 4 2 + -A 5 3 + A 2 4 + A 3 5 + A 0 6 + A 1 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matZ2, Fin.castSucc]

theorem proj_3_6 (A : Mat 8) : spinProj A 3 6 = A 3 0 + A 2 1 + -A 1 2 + -A 0 3 + A 7 4 + A 6 5 + -A 5 6 + -A 4 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matZ2, Fin.castSucc]

theorem proj_4_0 (A : Mat 8) : spinProj A 4 0 = -A 3 0 + A 2 1 + -A 1 2 + A 0 3 + -A 7 4 + A 6 5 + -A 5 6 + A 4 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_4_1 (A : Mat 8) : spinProj A 4 1 = -A 1 0 + A 0 1 + A 3 2 + -A 2 3 + A 5 4 + -A 4 5 + -A 7 6 + A 6 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_4_2 (A : Mat 8) : spinProj A 4 2 = A 5 0 + -A 4 1 + -A 7 2 + A 6 3 + A 1 4 + -A 0 5 + -A 3 6 + A 2 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_4_3 (A : Mat 8) : spinProj A 4 3 = -A 4 0 + -A 5 1 + A 6 2 + A 7 3 + A 0 4 + A 1 5 + -A 2 6 + -A 3 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_4_4 (A : Mat 8) : spinProj A 4 4 = 0 := by
  rfl

theorem proj_4_5 (A : Mat 8) : spinProj A 4 5 = A 2 0 + A 3 1 + -A 0 2 + -A 1 3 + A 6 4 + A 7 5 + -A 4 6 + -A 5 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_4_6 (A : Mat 8) : spinProj A 4 6 = A 7 0 + A 6 1 + A 5 2 + A 4 3 + -A 3 4 + -A 2 5 + -A 1 6 + -A 0 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_5_0 (A : Mat 8) : spinProj A 5 0 = -A 1 0 + A 0 1 + A 3 2 + -A 2 3 + -A 5 4 + A 4 5 + A 7 6 + -A 6 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_5_1 (A : Mat 8) : spinProj A 5 1 = A 3 0 + -A 2 1 + A 1 2 + -A 0 3 + -A 7 4 + A 6 5 + -A 5 6 + A 4 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_5_2 (A : Mat 8) : spinProj A 5 2 = -A 7 0 + A 6 1 + -A 5 2 + A 4 3 + -A 3 4 + A 2 5 + -A 1 6 + A 0 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_5_3 (A : Mat 8) : spinProj A 5 3 = A 6 0 + A 7 1 + A 4 2 + A 5 3 + -A 2 4 + -A 3 5 + -A 0 6 + -A 1 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matZ2, Fin.castSucc]

theorem proj_5_4 (A : Mat 8) : spinProj A 5 4 = -A 2 0 + -A 3 1 + A 0 2 + A 1 3 + -A 6 4 + -A 7 5 + A 4 6 + A 5 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matX2, matZ2, Fin.castSucc]

theorem proj_5_5 (A : Mat 8) : spinProj A 5 5 = 0 := by
  rfl

theorem proj_5_6 (A : Mat 8) : spinProj A 5 6 = A 5 0 + A 4 1 + -A 7 2 + -A 6 3 + -A 1 4 + -A 0 5 + A 3 6 + A 2 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matZ2, Fin.castSucc]

theorem proj_6_0 (A : Mat 8) : spinProj A 6 0 = A 4 0 + -A 5 1 + A 6 2 + -A 7 3 + -A 0 4 + A 1 5 + -A 2 6 + A 3 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, Fin.castSucc]

theorem proj_6_1 (A : Mat 8) : spinProj A 6 1 = A 6 0 + -A 7 1 + -A 4 2 + A 5 3 + A 2 4 + -A 3 5 + -A 0 6 + A 1 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, Fin.castSucc]

theorem proj_6_2 (A : Mat 8) : spinProj A 6 2 = A 2 0 + -A 3 1 + -A 0 2 + A 1 3 + -A 6 4 + A 7 5 + A 4 6 + -A 5 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_6_3 (A : Mat 8) : spinProj A 6 3 = -A 3 0 + -A 2 1 + A 1 2 + A 0 3 + -A 7 4 + -A 6 5 + A 5 6 + A 4 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matZ2, Fin.castSucc]

theorem proj_6_4 (A : Mat 8) : spinProj A 6 4 = -A 7 0 + -A 6 1 + -A 5 2 + -A 4 3 + A 3 4 + A 2 5 + A 1 6 + A 0 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2, Fin.castSucc]

theorem proj_6_5 (A : Mat 8) : spinProj A 6 5 = -A 5 0 + -A 4 1 + A 7 2 + A 6 3 + A 1 4 + A 0 5 + -A 3 6 + -A 2 7 := by
  simp [spinProj, matTrace, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, matZ2, Fin.castSucc]

theorem proj_6_6 (A : Mat 8) : spinProj A 6 6 = 0 := by
  rfl

theorem perp_0_0 (A : Mat 8) : perpProj A 0 0 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_0_1 (A : Mat 8) : perpProj A 0 1 = (matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_0_2 (A : Mat 8) : perpProj A 0 2 = (matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_0_3 (A : Mat 8) : perpProj A 0 3 = (matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_0_4 (A : Mat 8) : perpProj A 0 4 = (matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_0_5 (A : Mat 8) : perpProj A 0 5 = (matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_0_6 (A : Mat 8) : perpProj A 0 6 = (matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_0_7 (A : Mat 8) : perpProj A 0 7 = (matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_0 (A : Mat 8) : perpProj A 1 0 = -(matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_1 (A : Mat 8) : perpProj A 1 1 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_2 (A : Mat 8) : perpProj A 1 2 = (matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_3 (A : Mat 8) : perpProj A 1 3 = -(matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_4 (A : Mat 8) : perpProj A 1 4 = (matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_5 (A : Mat 8) : perpProj A 1 5 = -(matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_6 (A : Mat 8) : perpProj A 1 6 = (matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_1_7 (A : Mat 8) : perpProj A 1 7 = -(matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_0 (A : Mat 8) : perpProj A 2 0 = -(matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_1 (A : Mat 8) : perpProj A 2 1 = -(matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_2 (A : Mat 8) : perpProj A 2 2 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_3 (A : Mat 8) : perpProj A 2 3 = (matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_4 (A : Mat 8) : perpProj A 2 4 = (matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_5 (A : Mat 8) : perpProj A 2 5 = -(matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_6 (A : Mat 8) : perpProj A 2 6 = -(matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_2_7 (A : Mat 8) : perpProj A 2 7 = (matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_0 (A : Mat 8) : perpProj A 3 0 = -(matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_1 (A : Mat 8) : perpProj A 3 1 = (matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_2 (A : Mat 8) : perpProj A 3 2 = -(matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_3 (A : Mat 8) : perpProj A 3 3 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_4 (A : Mat 8) : perpProj A 3 4 = -(matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_5 (A : Mat 8) : perpProj A 3 5 = -(matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_6 (A : Mat 8) : perpProj A 3 6 = (matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_3_7 (A : Mat 8) : perpProj A 3 7 = (matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_0 (A : Mat 8) : perpProj A 4 0 = -(matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_1 (A : Mat 8) : perpProj A 4 1 = -(matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_2 (A : Mat 8) : perpProj A 4 2 = -(matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_3 (A : Mat 8) : perpProj A 4 3 = (matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_4 (A : Mat 8) : perpProj A 4 4 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_5 (A : Mat 8) : perpProj A 4 5 = (matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_6 (A : Mat 8) : perpProj A 4 6 = (matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_4_7 (A : Mat 8) : perpProj A 4 7 = -(matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_0 (A : Mat 8) : perpProj A 5 0 = -(matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_1 (A : Mat 8) : perpProj A 5 1 = (matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_2 (A : Mat 8) : perpProj A 5 2 = (matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_3 (A : Mat 8) : perpProj A 5 3 = (matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_4 (A : Mat 8) : perpProj A 5 4 = -(matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_5 (A : Mat 8) : perpProj A 5 5 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_6 (A : Mat 8) : perpProj A 5 6 = -(matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_5_7 (A : Mat 8) : perpProj A 5 7 = -(matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_0 (A : Mat 8) : perpProj A 6 0 = -(matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_1 (A : Mat 8) : perpProj A 6 1 = -(matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_2 (A : Mat 8) : perpProj A 6 2 = (matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_3 (A : Mat 8) : perpProj A 6 3 = -(matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_4 (A : Mat 8) : perpProj A 6 4 = -(matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_5 (A : Mat 8) : perpProj A 6 5 = (matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_6 (A : Mat 8) : perpProj A 6 6 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_6_7 (A : Mat 8) : perpProj A 6 7 = (matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_0 (A : Mat 8) : perpProj A 7 0 = -(matTrace (matMul (cliffG 1) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_1 (A : Mat 8) : perpProj A 7 1 = (matTrace (matMul (cliffG 4) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_2 (A : Mat 8) : perpProj A 7 2 = -(matTrace (matMul (cliffG 0) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_3 (A : Mat 8) : perpProj A 7 3 = -(matTrace (matMul (cliffG 5) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_4 (A : Mat 8) : perpProj A 7 4 = (matTrace (matMul (cliffG 2) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_5 (A : Mat 8) : perpProj A 7 5 = (matTrace (matMul (cliffG 3) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_6 (A : Mat 8) : perpProj A 7 6 = -(matTrace (matMul (cliffG 6) A)) := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem perp_7_7 (A : Mat 8) : perpProj A 7 7 = 0 := by
  simp [perpProj, sum7, cliffG, kron22, kron42, matJ2, matI2, matX2, matZ2]

theorem brj_0_0 (A : Mat 8) : matBracket A (cliffG 6) 0 0 = A 0 1 + A 1 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_0_1 (A : Mat 8) : matBracket A (cliffG 6) 0 1 = -A 0 0 + A 1 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_0_2 (A : Mat 8) : matBracket A (cliffG 6) 0 2 = A 0 3 + A 1 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_0_3 (A : Mat 8) : matBracket A (cliffG 6) 0 3 = -A 0 2 + A 1 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_0_4 (A : Mat 8) : matBracket A (cliffG 6) 0 4 = A 0 5 + A 1 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_0_5 (A : Mat 8) : matBracket A (cliffG 6) 0 5 = -A 0 4 + A 1 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_0_6 (A : Mat 8) : matBracket A (cliffG 6) 0 6 = A 0 7 + A 1 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_0_7 (A : Mat 8) : matBracket A (cliffG 6) 0 7 = -A 0 6 + A 1 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_1_0 (A : Mat 8) : matBracket A (cliffG 6) 1 0 = A 1 1 + -A 0 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_1_1 (A : Mat 8) : matBracket A (cliffG 6) 1 1 = -A 1 0 + -A 0 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_1_2 (A : Mat 8) : matBracket A (cliffG 6) 1 2 = A 1 3 + -A 0 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_1_3 (A : Mat 8) : matBracket A (cliffG 6) 1 3 = -A 1 2 + -A 0 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_1_4 (A : Mat 8) : matBracket A (cliffG 6) 1 4 = A 1 5 + -A 0 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_1_5 (A : Mat 8) : matBracket A (cliffG 6) 1 5 = -A 1 4 + -A 0 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_1_6 (A : Mat 8) : matBracket A (cliffG 6) 1 6 = A 1 7 + -A 0 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_1_7 (A : Mat 8) : matBracket A (cliffG 6) 1 7 = -A 1 6 + -A 0 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_2_0 (A : Mat 8) : matBracket A (cliffG 6) 2 0 = A 2 1 + A 3 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_2_1 (A : Mat 8) : matBracket A (cliffG 6) 2 1 = -A 2 0 + A 3 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_2_2 (A : Mat 8) : matBracket A (cliffG 6) 2 2 = A 2 3 + A 3 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_2_3 (A : Mat 8) : matBracket A (cliffG 6) 2 3 = -A 2 2 + A 3 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_2_4 (A : Mat 8) : matBracket A (cliffG 6) 2 4 = A 2 5 + A 3 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_2_5 (A : Mat 8) : matBracket A (cliffG 6) 2 5 = -A 2 4 + A 3 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_2_6 (A : Mat 8) : matBracket A (cliffG 6) 2 6 = A 2 7 + A 3 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_2_7 (A : Mat 8) : matBracket A (cliffG 6) 2 7 = -A 2 6 + A 3 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_3_0 (A : Mat 8) : matBracket A (cliffG 6) 3 0 = A 3 1 + -A 2 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_3_1 (A : Mat 8) : matBracket A (cliffG 6) 3 1 = -A 3 0 + -A 2 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_3_2 (A : Mat 8) : matBracket A (cliffG 6) 3 2 = A 3 3 + -A 2 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_3_3 (A : Mat 8) : matBracket A (cliffG 6) 3 3 = -A 3 2 + -A 2 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_3_4 (A : Mat 8) : matBracket A (cliffG 6) 3 4 = A 3 5 + -A 2 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_3_5 (A : Mat 8) : matBracket A (cliffG 6) 3 5 = -A 3 4 + -A 2 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_3_6 (A : Mat 8) : matBracket A (cliffG 6) 3 6 = A 3 7 + -A 2 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_3_7 (A : Mat 8) : matBracket A (cliffG 6) 3 7 = -A 3 6 + -A 2 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_4_0 (A : Mat 8) : matBracket A (cliffG 6) 4 0 = A 4 1 + A 5 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_4_1 (A : Mat 8) : matBracket A (cliffG 6) 4 1 = -A 4 0 + A 5 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_4_2 (A : Mat 8) : matBracket A (cliffG 6) 4 2 = A 4 3 + A 5 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_4_3 (A : Mat 8) : matBracket A (cliffG 6) 4 3 = -A 4 2 + A 5 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_4_4 (A : Mat 8) : matBracket A (cliffG 6) 4 4 = A 4 5 + A 5 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_4_5 (A : Mat 8) : matBracket A (cliffG 6) 4 5 = -A 4 4 + A 5 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_4_6 (A : Mat 8) : matBracket A (cliffG 6) 4 6 = A 4 7 + A 5 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_4_7 (A : Mat 8) : matBracket A (cliffG 6) 4 7 = -A 4 6 + A 5 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_5_0 (A : Mat 8) : matBracket A (cliffG 6) 5 0 = A 5 1 + -A 4 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_5_1 (A : Mat 8) : matBracket A (cliffG 6) 5 1 = -A 5 0 + -A 4 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_5_2 (A : Mat 8) : matBracket A (cliffG 6) 5 2 = A 5 3 + -A 4 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_5_3 (A : Mat 8) : matBracket A (cliffG 6) 5 3 = -A 5 2 + -A 4 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_5_4 (A : Mat 8) : matBracket A (cliffG 6) 5 4 = A 5 5 + -A 4 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_5_5 (A : Mat 8) : matBracket A (cliffG 6) 5 5 = -A 5 4 + -A 4 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_5_6 (A : Mat 8) : matBracket A (cliffG 6) 5 6 = A 5 7 + -A 4 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_5_7 (A : Mat 8) : matBracket A (cliffG 6) 5 7 = -A 5 6 + -A 4 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_6_0 (A : Mat 8) : matBracket A (cliffG 6) 6 0 = A 6 1 + A 7 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_6_1 (A : Mat 8) : matBracket A (cliffG 6) 6 1 = -A 6 0 + A 7 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_6_2 (A : Mat 8) : matBracket A (cliffG 6) 6 2 = A 6 3 + A 7 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_6_3 (A : Mat 8) : matBracket A (cliffG 6) 6 3 = -A 6 2 + A 7 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_6_4 (A : Mat 8) : matBracket A (cliffG 6) 6 4 = A 6 5 + A 7 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_6_5 (A : Mat 8) : matBracket A (cliffG 6) 6 5 = -A 6 4 + A 7 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_6_6 (A : Mat 8) : matBracket A (cliffG 6) 6 6 = A 6 7 + A 7 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_6_7 (A : Mat 8) : matBracket A (cliffG 6) 6 7 = -A 6 6 + A 7 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]

theorem brj_7_0 (A : Mat 8) : matBracket A (cliffG 6) 7 0 = A 7 1 + -A 6 0 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_7_1 (A : Mat 8) : matBracket A (cliffG 6) 7 1 = -A 7 0 + -A 6 1 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_7_2 (A : Mat 8) : matBracket A (cliffG 6) 7 2 = A 7 3 + -A 6 2 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_7_3 (A : Mat 8) : matBracket A (cliffG 6) 7 3 = -A 7 2 + -A 6 3 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_7_4 (A : Mat 8) : matBracket A (cliffG 6) 7 4 = A 7 5 + -A 6 4 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_7_5 (A : Mat 8) : matBracket A (cliffG 6) 7 5 = -A 7 4 + -A 6 5 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_7_6 (A : Mat 8) : matBracket A (cliffG 6) 7 6 = A 7 7 + -A 6 6 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem brj_7_7 (A : Mat 8) : matBracket A (cliffG 6) 7 7 = -A 7 6 + -A 6 7 := by
  simp [matBracket, matSub, matMul, finSum, cliffG, kron22, kron42, matJ2, matI2, Fin.castSucc]; ring

theorem c7_0_0 (t : Fin 3 → Int) : cartanSO7 t 0 0 = 0 := by
  rfl

theorem c7_0_1 (t : Fin 3 → Int) : cartanSO7 t 0 1 = 0 := by
  rfl

theorem c7_0_2 (t : Fin 3 → Int) : cartanSO7 t 0 2 = 0 := by
  rfl

theorem c7_0_3 (t : Fin 3 → Int) : cartanSO7 t 0 3 = 0 := by
  rfl

theorem c7_0_4 (t : Fin 3 → Int) : cartanSO7 t 0 4 = 0 := by
  rfl

theorem c7_0_5 (t : Fin 3 → Int) : cartanSO7 t 0 5 = t 0 := by
  rfl

theorem c7_0_6 (t : Fin 3 → Int) : cartanSO7 t 0 6 = 0 := by
  rfl

theorem c7_1_0 (t : Fin 3 → Int) : cartanSO7 t 1 0 = 0 := by
  rfl

theorem c7_1_1 (t : Fin 3 → Int) : cartanSO7 t 1 1 = 0 := by
  rfl

theorem c7_1_2 (t : Fin 3 → Int) : cartanSO7 t 1 2 = 0 := by
  rfl

theorem c7_1_3 (t : Fin 3 → Int) : cartanSO7 t 1 3 = 0 := by
  rfl

theorem c7_1_4 (t : Fin 3 → Int) : cartanSO7 t 1 4 = t 1 := by
  rfl

theorem c7_1_5 (t : Fin 3 → Int) : cartanSO7 t 1 5 = 0 := by
  rfl

theorem c7_1_6 (t : Fin 3 → Int) : cartanSO7 t 1 6 = 0 := by
  rfl

theorem c7_2_0 (t : Fin 3 → Int) : cartanSO7 t 2 0 = 0 := by
  rfl

theorem c7_2_1 (t : Fin 3 → Int) : cartanSO7 t 2 1 = 0 := by
  rfl

theorem c7_2_2 (t : Fin 3 → Int) : cartanSO7 t 2 2 = 0 := by
  rfl

theorem c7_2_3 (t : Fin 3 → Int) : cartanSO7 t 2 3 = t 2 := by
  rfl

theorem c7_2_4 (t : Fin 3 → Int) : cartanSO7 t 2 4 = 0 := by
  rfl

theorem c7_2_5 (t : Fin 3 → Int) : cartanSO7 t 2 5 = 0 := by
  rfl

theorem c7_2_6 (t : Fin 3 → Int) : cartanSO7 t 2 6 = 0 := by
  rfl

theorem c7_3_0 (t : Fin 3 → Int) : cartanSO7 t 3 0 = 0 := by
  rfl

theorem c7_3_1 (t : Fin 3 → Int) : cartanSO7 t 3 1 = 0 := by
  rfl

theorem c7_3_2 (t : Fin 3 → Int) : cartanSO7 t 3 2 = -t 2 := by
  rfl

theorem c7_3_3 (t : Fin 3 → Int) : cartanSO7 t 3 3 = 0 := by
  rfl

theorem c7_3_4 (t : Fin 3 → Int) : cartanSO7 t 3 4 = 0 := by
  rfl

theorem c7_3_5 (t : Fin 3 → Int) : cartanSO7 t 3 5 = 0 := by
  rfl

theorem c7_3_6 (t : Fin 3 → Int) : cartanSO7 t 3 6 = 0 := by
  rfl

theorem c7_4_0 (t : Fin 3 → Int) : cartanSO7 t 4 0 = 0 := by
  rfl

theorem c7_4_1 (t : Fin 3 → Int) : cartanSO7 t 4 1 = -t 1 := by
  rfl

theorem c7_4_2 (t : Fin 3 → Int) : cartanSO7 t 4 2 = 0 := by
  rfl

theorem c7_4_3 (t : Fin 3 → Int) : cartanSO7 t 4 3 = 0 := by
  rfl

theorem c7_4_4 (t : Fin 3 → Int) : cartanSO7 t 4 4 = 0 := by
  rfl

theorem c7_4_5 (t : Fin 3 → Int) : cartanSO7 t 4 5 = 0 := by
  rfl

theorem c7_4_6 (t : Fin 3 → Int) : cartanSO7 t 4 6 = 0 := by
  rfl

theorem c7_5_0 (t : Fin 3 → Int) : cartanSO7 t 5 0 = -t 0 := by
  rfl

theorem c7_5_1 (t : Fin 3 → Int) : cartanSO7 t 5 1 = 0 := by
  rfl

theorem c7_5_2 (t : Fin 3 → Int) : cartanSO7 t 5 2 = 0 := by
  rfl

theorem c7_5_3 (t : Fin 3 → Int) : cartanSO7 t 5 3 = 0 := by
  rfl

theorem c7_5_4 (t : Fin 3 → Int) : cartanSO7 t 5 4 = 0 := by
  rfl

theorem c7_5_5 (t : Fin 3 → Int) : cartanSO7 t 5 5 = 0 := by
  rfl

theorem c7_5_6 (t : Fin 3 → Int) : cartanSO7 t 5 6 = 0 := by
  rfl

theorem c7_6_0 (t : Fin 3 → Int) : cartanSO7 t 6 0 = 0 := by
  rfl

theorem c7_6_1 (t : Fin 3 → Int) : cartanSO7 t 6 1 = 0 := by
  rfl

theorem c7_6_2 (t : Fin 3 → Int) : cartanSO7 t 6 2 = 0 := by
  rfl

theorem c7_6_3 (t : Fin 3 → Int) : cartanSO7 t 6 3 = 0 := by
  rfl

theorem c7_6_4 (t : Fin 3 → Int) : cartanSO7 t 6 4 = 0 := by
  rfl

theorem c7_6_5 (t : Fin 3 → Int) : cartanSO7 t 6 5 = 0 := by
  rfl

theorem c7_6_6 (t : Fin 3 → Int) : cartanSO7 t 6 6 = 0 := by
  rfl

theorem c8_0_0 (lam : Fin 4 → Int) : cartanSO8 lam 0 0 = 0 := by
  rfl

theorem c8_0_1 (lam : Fin 4 → Int) : cartanSO8 lam 0 1 = -lam 0 := by
  rfl

theorem c8_0_2 (lam : Fin 4 → Int) : cartanSO8 lam 0 2 = 0 := by
  rfl

theorem c8_0_3 (lam : Fin 4 → Int) : cartanSO8 lam 0 3 = 0 := by
  rfl

theorem c8_0_4 (lam : Fin 4 → Int) : cartanSO8 lam 0 4 = 0 := by
  rfl

theorem c8_0_5 (lam : Fin 4 → Int) : cartanSO8 lam 0 5 = 0 := by
  rfl

theorem c8_0_6 (lam : Fin 4 → Int) : cartanSO8 lam 0 6 = 0 := by
  rfl

theorem c8_0_7 (lam : Fin 4 → Int) : cartanSO8 lam 0 7 = 0 := by
  rfl

theorem c8_1_0 (lam : Fin 4 → Int) : cartanSO8 lam 1 0 = lam 0 := by
  rfl

theorem c8_1_1 (lam : Fin 4 → Int) : cartanSO8 lam 1 1 = 0 := by
  rfl

theorem c8_1_2 (lam : Fin 4 → Int) : cartanSO8 lam 1 2 = 0 := by
  rfl

theorem c8_1_3 (lam : Fin 4 → Int) : cartanSO8 lam 1 3 = 0 := by
  rfl

theorem c8_1_4 (lam : Fin 4 → Int) : cartanSO8 lam 1 4 = 0 := by
  rfl

theorem c8_1_5 (lam : Fin 4 → Int) : cartanSO8 lam 1 5 = 0 := by
  rfl

theorem c8_1_6 (lam : Fin 4 → Int) : cartanSO8 lam 1 6 = 0 := by
  rfl

theorem c8_1_7 (lam : Fin 4 → Int) : cartanSO8 lam 1 7 = 0 := by
  rfl

theorem c8_2_0 (lam : Fin 4 → Int) : cartanSO8 lam 2 0 = 0 := by
  rfl

theorem c8_2_1 (lam : Fin 4 → Int) : cartanSO8 lam 2 1 = 0 := by
  rfl

theorem c8_2_2 (lam : Fin 4 → Int) : cartanSO8 lam 2 2 = 0 := by
  rfl

theorem c8_2_3 (lam : Fin 4 → Int) : cartanSO8 lam 2 3 = -lam 1 := by
  rfl

theorem c8_2_4 (lam : Fin 4 → Int) : cartanSO8 lam 2 4 = 0 := by
  rfl

theorem c8_2_5 (lam : Fin 4 → Int) : cartanSO8 lam 2 5 = 0 := by
  rfl

theorem c8_2_6 (lam : Fin 4 → Int) : cartanSO8 lam 2 6 = 0 := by
  rfl

theorem c8_2_7 (lam : Fin 4 → Int) : cartanSO8 lam 2 7 = 0 := by
  rfl

theorem c8_3_0 (lam : Fin 4 → Int) : cartanSO8 lam 3 0 = 0 := by
  rfl

theorem c8_3_1 (lam : Fin 4 → Int) : cartanSO8 lam 3 1 = 0 := by
  rfl

theorem c8_3_2 (lam : Fin 4 → Int) : cartanSO8 lam 3 2 = lam 1 := by
  rfl

theorem c8_3_3 (lam : Fin 4 → Int) : cartanSO8 lam 3 3 = 0 := by
  rfl

theorem c8_3_4 (lam : Fin 4 → Int) : cartanSO8 lam 3 4 = 0 := by
  rfl

theorem c8_3_5 (lam : Fin 4 → Int) : cartanSO8 lam 3 5 = 0 := by
  rfl

theorem c8_3_6 (lam : Fin 4 → Int) : cartanSO8 lam 3 6 = 0 := by
  rfl

theorem c8_3_7 (lam : Fin 4 → Int) : cartanSO8 lam 3 7 = 0 := by
  rfl

theorem c8_4_0 (lam : Fin 4 → Int) : cartanSO8 lam 4 0 = 0 := by
  rfl

theorem c8_4_1 (lam : Fin 4 → Int) : cartanSO8 lam 4 1 = 0 := by
  rfl

theorem c8_4_2 (lam : Fin 4 → Int) : cartanSO8 lam 4 2 = 0 := by
  rfl

theorem c8_4_3 (lam : Fin 4 → Int) : cartanSO8 lam 4 3 = 0 := by
  rfl

theorem c8_4_4 (lam : Fin 4 → Int) : cartanSO8 lam 4 4 = 0 := by
  rfl

theorem c8_4_5 (lam : Fin 4 → Int) : cartanSO8 lam 4 5 = -lam 2 := by
  rfl

theorem c8_4_6 (lam : Fin 4 → Int) : cartanSO8 lam 4 6 = 0 := by
  rfl

theorem c8_4_7 (lam : Fin 4 → Int) : cartanSO8 lam 4 7 = 0 := by
  rfl

theorem c8_5_0 (lam : Fin 4 → Int) : cartanSO8 lam 5 0 = 0 := by
  rfl

theorem c8_5_1 (lam : Fin 4 → Int) : cartanSO8 lam 5 1 = 0 := by
  rfl

theorem c8_5_2 (lam : Fin 4 → Int) : cartanSO8 lam 5 2 = 0 := by
  rfl

theorem c8_5_3 (lam : Fin 4 → Int) : cartanSO8 lam 5 3 = 0 := by
  rfl

theorem c8_5_4 (lam : Fin 4 → Int) : cartanSO8 lam 5 4 = lam 2 := by
  rfl

theorem c8_5_5 (lam : Fin 4 → Int) : cartanSO8 lam 5 5 = 0 := by
  rfl

theorem c8_5_6 (lam : Fin 4 → Int) : cartanSO8 lam 5 6 = 0 := by
  rfl

theorem c8_5_7 (lam : Fin 4 → Int) : cartanSO8 lam 5 7 = 0 := by
  rfl

theorem c8_6_0 (lam : Fin 4 → Int) : cartanSO8 lam 6 0 = 0 := by
  rfl

theorem c8_6_1 (lam : Fin 4 → Int) : cartanSO8 lam 6 1 = 0 := by
  rfl

theorem c8_6_2 (lam : Fin 4 → Int) : cartanSO8 lam 6 2 = 0 := by
  rfl

theorem c8_6_3 (lam : Fin 4 → Int) : cartanSO8 lam 6 3 = 0 := by
  rfl

theorem c8_6_4 (lam : Fin 4 → Int) : cartanSO8 lam 6 4 = 0 := by
  rfl

theorem c8_6_5 (lam : Fin 4 → Int) : cartanSO8 lam 6 5 = 0 := by
  rfl

theorem c8_6_6 (lam : Fin 4 → Int) : cartanSO8 lam 6 6 = 0 := by
  rfl

theorem c8_6_7 (lam : Fin 4 → Int) : cartanSO8 lam 6 7 = -lam 3 := by
  rfl

theorem c8_7_0 (lam : Fin 4 → Int) : cartanSO8 lam 7 0 = 0 := by
  rfl

theorem c8_7_1 (lam : Fin 4 → Int) : cartanSO8 lam 7 1 = 0 := by
  rfl

theorem c8_7_2 (lam : Fin 4 → Int) : cartanSO8 lam 7 2 = 0 := by
  rfl

theorem c8_7_3 (lam : Fin 4 → Int) : cartanSO8 lam 7 3 = 0 := by
  rfl

theorem c8_7_4 (lam : Fin 4 → Int) : cartanSO8 lam 7 4 = 0 := by
  rfl

theorem c8_7_5 (lam : Fin 4 → Int) : cartanSO8 lam 7 5 = 0 := by
  rfl

theorem c8_7_6 (lam : Fin 4 → Int) : cartanSO8 lam 7 6 = lam 3 := by
  rfl

theorem c8_7_7 (lam : Fin 4 → Int) : cartanSO8 lam 7 7 = 0 := by
  rfl

theorem br7 (A B : Mat 7) (i j : Fin 7) : matBracket A B i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j + A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j - (B i 0 * A 0 j + B i 1 * A 1 j + B i 2 * A 2 j + B i 3 * A 3 j + B i 4 * A 4 j + B i 5 * A 5 j + B i 6 * A 6 j) := by
  simp only [matBracket, matSub, matMul, sum7]

theorem br8 (A B : Mat 8) (i j : Fin 8) : matBracket A B i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j + A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j - (B i 0 * A 0 j + B i 1 * A 1 j + B i 2 * A 2 j + B i 3 * A 3 j + B i 4 * A 4 j + B i 5 * A 5 j + B i 6 * A 6 j + B i 7 * A 7 j) := by
  simp only [matBracket, matSub, matMul, sum8]


theorem skew_bracket {n} {A B : Mat n} (hA : IsSkew A) (hB : IsSkew B) :
    IsSkew (matBracket A B) := by
  have ht (i j : Fin n) : matMul A B j i = matMul B A i j := by
    unfold matMul
    congr 1
    funext k
    rw [skew_get hA k j, skew_get hB i k]
    ring
  have ht' (i j : Fin n) : matMul B A j i = matMul A B i j := by
    unfold matMul
    congr 1
    funext k
    rw [skew_get hB k j, skew_get hA i k]
    ring
  apply skew_make
  intro i j
  change matMul A B j i - matMul B A j i = -(matMul A B i j - matMul B A i j)
  rw [ht i j, ht' i j]
  ring

theorem sum_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    ring

theorem mul_scale_left {n} (c : Int) (A B : Mat n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [← sum_mul]
  congr 1
  funext k
  ring

theorem mul_scale_right {n} (c : Int) (A B : Mat n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [← sum_mul]
  congr 1
  funext k
  ring

theorem trace_scale {n} (c : Int) (A B : Mat n) :
    matTrace (matMul A (matScale c B)) = c * matTrace (matMul A B) := by
  rw [mul_scale_right]
  exact sum_mul c _

theorem bracket_scale_left {n} (c : Int) (A B : Mat n) :
    matBracket (matScale c A) B = matScale c (matBracket A B) := by
  unfold matBracket
  rw [mul_scale_left, mul_scale_right]
  funext i j
  simp only [matScale, matSub]
  ring

theorem bracket_scale_right {n} (c : Int) (A B : Mat n) :
    matBracket A (matScale c B) = matScale c (matBracket A B) := by
  unfold matBracket
  rw [mul_scale_right, mul_scale_left]
  funext i j
  simp only [matScale, matSub]
  ring

theorem scale_scale {n} (c d : Int) (A : Mat n) :
    matScale c (matScale d A) = matScale (c*d) A := by
  funext i j
  simp only [matScale]
  ring

theorem scale_zero_iff {n} {c : Int} (hc : c ≠ 0) (A : Mat n) :
    matScale c A = matZero ↔ A = matZero := by
  constructor
  · intro h
    funext i j
    have h' := congrFun (congrFun h i) j
    change c * A i j = 0 at h'
    exact (mul_eq_zero.mp h').resolve_left hc
  · intro h
    rw [h]
    funext i j
    exact mul_zero c

theorem skew_scale_iff {n} {c : Int} (hc : c ≠ 0) (A : Mat n) :
    IsSkew (matScale c A) ↔ IsSkew A := by
  constructor
  · intro h
    apply skew_make
    intro i j
    have hh := skew_get h i j
    change c * A j i = -(c * A i j) at hh
    apply mul_left_cancel₀ hc
    simpa only [mul_neg] using hh
  · intro h
    apply skew_make
    intro i j
    change c * A j i = -(c * A i j)
    rw [skew_get h i j, mul_neg]

theorem spin_scale_iff {c : Int} (hc : c ≠ 0) (A : Mat 8) :
    InSpin7 (matScale c A) ↔ InSpin7 A := by
  unfold InSpin7
  rw [skew_scale_iff hc]
  simp only [trace_scale, mul_eq_zero, hc, false_or]

theorem su_scale_iff {c : Int} (hc : c ≠ 0) (A : Mat 8) :
    InSU4 (matScale c A) ↔ InSU4 A := by
  unfold InSU4 InU4
  rw [skew_scale_iff hc, bracket_scale_left, scale_zero_iff hc, trace_scale]
  simp only [mul_eq_zero, hc, false_or]



theorem skew_zero {n : Nat} : IsSkew (matZero : Mat n) := by
  apply skew_make
  intro i j
  simp [matZero]

theorem skew_add {n : Nat} {A B : Mat n} (hA : IsSkew A) (hB : IsSkew B) :
    IsSkew (matAdd A B) := by
  apply skew_make
  intro i j
  change A j i + B j i = -(A i j + B i j)
  rw [skew_get hA i j, skew_get hB i j]
  ring

theorem eq_of_upper {n : Nat} {A B : Mat n} (hA : IsSkew A) (hB : IsSkew B)
    (h : ∀ i j, i < j → A i j = B i j) : A = B := by
  funext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · exact h i j hij
  · subst j
    rw [skew_diag hA, skew_diag hB]
  · rw [skew_get hA j i, skew_get hB j i, h j i hij]

theorem proj_skew (A : Mat 8) : IsSkew (spinProj A) := by
  apply skew_make
  intro i j
  fin_cases i
  · fin_cases j
    · change (spinProj A) 0 0 = -(spinProj A) 0 0
      simp only [proj_0_0]; ring
    · change (spinProj A) 1 0 = -(spinProj A) 0 1
      simp only [proj_1_0, proj_0_1]; ring
    · change (spinProj A) 2 0 = -(spinProj A) 0 2
      simp only [proj_2_0, proj_0_2]; ring
    · change (spinProj A) 3 0 = -(spinProj A) 0 3
      simp only [proj_3_0, proj_0_3]; ring
    · change (spinProj A) 4 0 = -(spinProj A) 0 4
      simp only [proj_4_0, proj_0_4]; ring
    · change (spinProj A) 5 0 = -(spinProj A) 0 5
      simp only [proj_5_0, proj_0_5]; ring
    · change (spinProj A) 6 0 = -(spinProj A) 0 6
      simp only [proj_6_0, proj_0_6]; ring
  · fin_cases j
    · change (spinProj A) 0 1 = -(spinProj A) 1 0
      simp only [proj_0_1, proj_1_0]; ring
    · change (spinProj A) 1 1 = -(spinProj A) 1 1
      simp only [proj_1_1]; ring
    · change (spinProj A) 2 1 = -(spinProj A) 1 2
      simp only [proj_2_1, proj_1_2]; ring
    · change (spinProj A) 3 1 = -(spinProj A) 1 3
      simp only [proj_3_1, proj_1_3]; ring
    · change (spinProj A) 4 1 = -(spinProj A) 1 4
      simp only [proj_4_1, proj_1_4]; ring
    · change (spinProj A) 5 1 = -(spinProj A) 1 5
      simp only [proj_5_1, proj_1_5]; ring
    · change (spinProj A) 6 1 = -(spinProj A) 1 6
      simp only [proj_6_1, proj_1_6]; ring
  · fin_cases j
    · change (spinProj A) 0 2 = -(spinProj A) 2 0
      simp only [proj_0_2, proj_2_0]; ring
    · change (spinProj A) 1 2 = -(spinProj A) 2 1
      simp only [proj_1_2, proj_2_1]; ring
    · change (spinProj A) 2 2 = -(spinProj A) 2 2
      simp only [proj_2_2]; ring
    · change (spinProj A) 3 2 = -(spinProj A) 2 3
      simp only [proj_3_2, proj_2_3]; ring
    · change (spinProj A) 4 2 = -(spinProj A) 2 4
      simp only [proj_4_2, proj_2_4]; ring
    · change (spinProj A) 5 2 = -(spinProj A) 2 5
      simp only [proj_5_2, proj_2_5]; ring
    · change (spinProj A) 6 2 = -(spinProj A) 2 6
      simp only [proj_6_2, proj_2_6]; ring
  · fin_cases j
    · change (spinProj A) 0 3 = -(spinProj A) 3 0
      simp only [proj_0_3, proj_3_0]; ring
    · change (spinProj A) 1 3 = -(spinProj A) 3 1
      simp only [proj_1_3, proj_3_1]; ring
    · change (spinProj A) 2 3 = -(spinProj A) 3 2
      simp only [proj_2_3, proj_3_2]; ring
    · change (spinProj A) 3 3 = -(spinProj A) 3 3
      simp only [proj_3_3]; ring
    · change (spinProj A) 4 3 = -(spinProj A) 3 4
      simp only [proj_4_3, proj_3_4]; ring
    · change (spinProj A) 5 3 = -(spinProj A) 3 5
      simp only [proj_5_3, proj_3_5]; ring
    · change (spinProj A) 6 3 = -(spinProj A) 3 6
      simp only [proj_6_3, proj_3_6]; ring
  · fin_cases j
    · change (spinProj A) 0 4 = -(spinProj A) 4 0
      simp only [proj_0_4, proj_4_0]; ring
    · change (spinProj A) 1 4 = -(spinProj A) 4 1
      simp only [proj_1_4, proj_4_1]; ring
    · change (spinProj A) 2 4 = -(spinProj A) 4 2
      simp only [proj_2_4, proj_4_2]; ring
    · change (spinProj A) 3 4 = -(spinProj A) 4 3
      simp only [proj_3_4, proj_4_3]; ring
    · change (spinProj A) 4 4 = -(spinProj A) 4 4
      simp only [proj_4_4]; ring
    · change (spinProj A) 5 4 = -(spinProj A) 4 5
      simp only [proj_5_4, proj_4_5]; ring
    · change (spinProj A) 6 4 = -(spinProj A) 4 6
      simp only [proj_6_4, proj_4_6]; ring
  · fin_cases j
    · change (spinProj A) 0 5 = -(spinProj A) 5 0
      simp only [proj_0_5, proj_5_0]; ring
    · change (spinProj A) 1 5 = -(spinProj A) 5 1
      simp only [proj_1_5, proj_5_1]; ring
    · change (spinProj A) 2 5 = -(spinProj A) 5 2
      simp only [proj_2_5, proj_5_2]; ring
    · change (spinProj A) 3 5 = -(spinProj A) 5 3
      simp only [proj_3_5, proj_5_3]; ring
    · change (spinProj A) 4 5 = -(spinProj A) 5 4
      simp only [proj_4_5, proj_5_4]; ring
    · change (spinProj A) 5 5 = -(spinProj A) 5 5
      simp only [proj_5_5]; ring
    · change (spinProj A) 6 5 = -(spinProj A) 5 6
      simp only [proj_6_5, proj_5_6]; ring
  · fin_cases j
    · change (spinProj A) 0 6 = -(spinProj A) 6 0
      simp only [proj_0_6, proj_6_0]; ring
    · change (spinProj A) 1 6 = -(spinProj A) 6 1
      simp only [proj_1_6, proj_6_1]; ring
    · change (spinProj A) 2 6 = -(spinProj A) 6 2
      simp only [proj_2_6, proj_6_2]; ring
    · change (spinProj A) 3 6 = -(spinProj A) 6 3
      simp only [proj_3_6, proj_6_3]; ring
    · change (spinProj A) 4 6 = -(spinProj A) 6 4
      simp only [proj_4_6, proj_6_4]; ring
    · change (spinProj A) 5 6 = -(spinProj A) 6 5
      simp only [proj_5_6, proj_6_5]; ring
    · change (spinProj A) 6 6 = -(spinProj A) 6 6
      simp only [proj_6_6]; ring

theorem perp_skew (A : Mat 8) : IsSkew (perpProj A) := by
  apply skew_make
  intro i j
  fin_cases i
  · fin_cases j
    · change (perpProj A) 0 0 = -(perpProj A) 0 0
      simp only [perp_0_0]; ring
    · change (perpProj A) 1 0 = -(perpProj A) 0 1
      simp only [perp_1_0, perp_0_1]
    · change (perpProj A) 2 0 = -(perpProj A) 0 2
      simp only [perp_2_0, perp_0_2]
    · change (perpProj A) 3 0 = -(perpProj A) 0 3
      simp only [perp_3_0, perp_0_3]
    · change (perpProj A) 4 0 = -(perpProj A) 0 4
      simp only [perp_4_0, perp_0_4]
    · change (perpProj A) 5 0 = -(perpProj A) 0 5
      simp only [perp_5_0, perp_0_5]
    · change (perpProj A) 6 0 = -(perpProj A) 0 6
      simp only [perp_6_0, perp_0_6]
    · change (perpProj A) 7 0 = -(perpProj A) 0 7
      simp only [perp_7_0, perp_0_7]
  · fin_cases j
    · change (perpProj A) 0 1 = -(perpProj A) 1 0
      simp only [perp_0_1, perp_1_0]; ring
    · change (perpProj A) 1 1 = -(perpProj A) 1 1
      simp only [perp_1_1]; ring
    · change (perpProj A) 2 1 = -(perpProj A) 1 2
      simp only [perp_2_1, perp_1_2]
    · change (perpProj A) 3 1 = -(perpProj A) 1 3
      simp only [perp_3_1, perp_1_3]; ring
    · change (perpProj A) 4 1 = -(perpProj A) 1 4
      simp only [perp_4_1, perp_1_4]
    · change (perpProj A) 5 1 = -(perpProj A) 1 5
      simp only [perp_5_1, perp_1_5]; ring
    · change (perpProj A) 6 1 = -(perpProj A) 1 6
      simp only [perp_6_1, perp_1_6]
    · change (perpProj A) 7 1 = -(perpProj A) 1 7
      simp only [perp_7_1, perp_1_7]; ring
  · fin_cases j
    · change (perpProj A) 0 2 = -(perpProj A) 2 0
      simp only [perp_0_2, perp_2_0]; ring
    · change (perpProj A) 1 2 = -(perpProj A) 2 1
      simp only [perp_1_2, perp_2_1]; ring
    · change (perpProj A) 2 2 = -(perpProj A) 2 2
      simp only [perp_2_2]; ring
    · change (perpProj A) 3 2 = -(perpProj A) 2 3
      simp only [perp_3_2, perp_2_3]
    · change (perpProj A) 4 2 = -(perpProj A) 2 4
      simp only [perp_4_2, perp_2_4]
    · change (perpProj A) 5 2 = -(perpProj A) 2 5
      simp only [perp_5_2, perp_2_5]; ring
    · change (perpProj A) 6 2 = -(perpProj A) 2 6
      simp only [perp_6_2, perp_2_6]; ring
    · change (perpProj A) 7 2 = -(perpProj A) 2 7
      simp only [perp_7_2, perp_2_7]
  · fin_cases j
    · change (perpProj A) 0 3 = -(perpProj A) 3 0
      simp only [perp_0_3, perp_3_0]; ring
    · change (perpProj A) 1 3 = -(perpProj A) 3 1
      simp only [perp_1_3, perp_3_1]
    · change (perpProj A) 2 3 = -(perpProj A) 3 2
      simp only [perp_2_3, perp_3_2]; ring
    · change (perpProj A) 3 3 = -(perpProj A) 3 3
      simp only [perp_3_3]; ring
    · change (perpProj A) 4 3 = -(perpProj A) 3 4
      simp only [perp_4_3, perp_3_4]; ring
    · change (perpProj A) 5 3 = -(perpProj A) 3 5
      simp only [perp_5_3, perp_3_5]; ring
    · change (perpProj A) 6 3 = -(perpProj A) 3 6
      simp only [perp_6_3, perp_3_6]
    · change (perpProj A) 7 3 = -(perpProj A) 3 7
      simp only [perp_7_3, perp_3_7]
  · fin_cases j
    · change (perpProj A) 0 4 = -(perpProj A) 4 0
      simp only [perp_0_4, perp_4_0]; ring
    · change (perpProj A) 1 4 = -(perpProj A) 4 1
      simp only [perp_1_4, perp_4_1]; ring
    · change (perpProj A) 2 4 = -(perpProj A) 4 2
      simp only [perp_2_4, perp_4_2]; ring
    · change (perpProj A) 3 4 = -(perpProj A) 4 3
      simp only [perp_3_4, perp_4_3]
    · change (perpProj A) 4 4 = -(perpProj A) 4 4
      simp only [perp_4_4]; ring
    · change (perpProj A) 5 4 = -(perpProj A) 4 5
      simp only [perp_5_4, perp_4_5]
    · change (perpProj A) 6 4 = -(perpProj A) 4 6
      simp only [perp_6_4, perp_4_6]
    · change (perpProj A) 7 4 = -(perpProj A) 4 7
      simp only [perp_7_4, perp_4_7]; ring
  · fin_cases j
    · change (perpProj A) 0 5 = -(perpProj A) 5 0
      simp only [perp_0_5, perp_5_0]; ring
    · change (perpProj A) 1 5 = -(perpProj A) 5 1
      simp only [perp_1_5, perp_5_1]
    · change (perpProj A) 2 5 = -(perpProj A) 5 2
      simp only [perp_2_5, perp_5_2]
    · change (perpProj A) 3 5 = -(perpProj A) 5 3
      simp only [perp_3_5, perp_5_3]
    · change (perpProj A) 4 5 = -(perpProj A) 5 4
      simp only [perp_4_5, perp_5_4]; ring
    · change (perpProj A) 5 5 = -(perpProj A) 5 5
      simp only [perp_5_5]; ring
    · change (perpProj A) 6 5 = -(perpProj A) 5 6
      simp only [perp_6_5, perp_5_6]; ring
    · change (perpProj A) 7 5 = -(perpProj A) 5 7
      simp only [perp_7_5, perp_5_7]; ring
  · fin_cases j
    · change (perpProj A) 0 6 = -(perpProj A) 6 0
      simp only [perp_0_6, perp_6_0]; ring
    · change (perpProj A) 1 6 = -(perpProj A) 6 1
      simp only [perp_1_6, perp_6_1]; ring
    · change (perpProj A) 2 6 = -(perpProj A) 6 2
      simp only [perp_2_6, perp_6_2]
    · change (perpProj A) 3 6 = -(perpProj A) 6 3
      simp only [perp_3_6, perp_6_3]; ring
    · change (perpProj A) 4 6 = -(perpProj A) 6 4
      simp only [perp_4_6, perp_6_4]; ring
    · change (perpProj A) 5 6 = -(perpProj A) 6 5
      simp only [perp_5_6, perp_6_5]
    · change (perpProj A) 6 6 = -(perpProj A) 6 6
      simp only [perp_6_6]; ring
    · change (perpProj A) 7 6 = -(perpProj A) 6 7
      simp only [perp_7_6, perp_6_7]
  · fin_cases j
    · change (perpProj A) 0 7 = -(perpProj A) 7 0
      simp only [perp_0_7, perp_7_0]; ring
    · change (perpProj A) 1 7 = -(perpProj A) 7 1
      simp only [perp_1_7, perp_7_1]
    · change (perpProj A) 2 7 = -(perpProj A) 7 2
      simp only [perp_2_7, perp_7_2]; ring
    · change (perpProj A) 3 7 = -(perpProj A) 7 3
      simp only [perp_3_7, perp_7_3]; ring
    · change (perpProj A) 4 7 = -(perpProj A) 7 4
      simp only [perp_4_7, perp_7_4]
    · change (perpProj A) 5 7 = -(perpProj A) 7 5
      simp only [perp_5_7, perp_7_5]
    · change (perpProj A) 6 7 = -(perpProj A) 7 6
      simp only [perp_6_7, perp_7_6]; ring
    · change (perpProj A) 7 7 = -(perpProj A) 7 7
      simp only [perp_7_7]; ring

theorem cart7_skew (t : Fin 3 → Int) : IsSkew (cartanSO7 t) := by
  apply skew_make
  intro i j
  fin_cases i
  · fin_cases j
    · change (cartanSO7 t) 0 0 = -(cartanSO7 t) 0 0
      simp only [c7_0_0]; ring
    · change (cartanSO7 t) 1 0 = -(cartanSO7 t) 0 1
      simp only [c7_1_0, c7_0_1]; ring
    · change (cartanSO7 t) 2 0 = -(cartanSO7 t) 0 2
      simp only [c7_2_0, c7_0_2]; ring
    · change (cartanSO7 t) 3 0 = -(cartanSO7 t) 0 3
      simp only [c7_3_0, c7_0_3]; ring
    · change (cartanSO7 t) 4 0 = -(cartanSO7 t) 0 4
      simp only [c7_4_0, c7_0_4]; ring
    · change (cartanSO7 t) 5 0 = -(cartanSO7 t) 0 5
      simp only [c7_5_0, c7_0_5]
    · change (cartanSO7 t) 6 0 = -(cartanSO7 t) 0 6
      simp only [c7_6_0, c7_0_6]; ring
  · fin_cases j
    · change (cartanSO7 t) 0 1 = -(cartanSO7 t) 1 0
      simp only [c7_0_1, c7_1_0]; ring
    · change (cartanSO7 t) 1 1 = -(cartanSO7 t) 1 1
      simp only [c7_1_1]; ring
    · change (cartanSO7 t) 2 1 = -(cartanSO7 t) 1 2
      simp only [c7_2_1, c7_1_2]; ring
    · change (cartanSO7 t) 3 1 = -(cartanSO7 t) 1 3
      simp only [c7_3_1, c7_1_3]; ring
    · change (cartanSO7 t) 4 1 = -(cartanSO7 t) 1 4
      simp only [c7_4_1, c7_1_4]
    · change (cartanSO7 t) 5 1 = -(cartanSO7 t) 1 5
      simp only [c7_5_1, c7_1_5]; ring
    · change (cartanSO7 t) 6 1 = -(cartanSO7 t) 1 6
      simp only [c7_6_1, c7_1_6]; ring
  · fin_cases j
    · change (cartanSO7 t) 0 2 = -(cartanSO7 t) 2 0
      simp only [c7_0_2, c7_2_0]; ring
    · change (cartanSO7 t) 1 2 = -(cartanSO7 t) 2 1
      simp only [c7_1_2, c7_2_1]; ring
    · change (cartanSO7 t) 2 2 = -(cartanSO7 t) 2 2
      simp only [c7_2_2]; ring
    · change (cartanSO7 t) 3 2 = -(cartanSO7 t) 2 3
      simp only [c7_3_2, c7_2_3]
    · change (cartanSO7 t) 4 2 = -(cartanSO7 t) 2 4
      simp only [c7_4_2, c7_2_4]; ring
    · change (cartanSO7 t) 5 2 = -(cartanSO7 t) 2 5
      simp only [c7_5_2, c7_2_5]; ring
    · change (cartanSO7 t) 6 2 = -(cartanSO7 t) 2 6
      simp only [c7_6_2, c7_2_6]; ring
  · fin_cases j
    · change (cartanSO7 t) 0 3 = -(cartanSO7 t) 3 0
      simp only [c7_0_3, c7_3_0]; ring
    · change (cartanSO7 t) 1 3 = -(cartanSO7 t) 3 1
      simp only [c7_1_3, c7_3_1]; ring
    · change (cartanSO7 t) 2 3 = -(cartanSO7 t) 3 2
      simp only [c7_2_3, c7_3_2]; ring
    · change (cartanSO7 t) 3 3 = -(cartanSO7 t) 3 3
      simp only [c7_3_3]; ring
    · change (cartanSO7 t) 4 3 = -(cartanSO7 t) 3 4
      simp only [c7_4_3, c7_3_4]; ring
    · change (cartanSO7 t) 5 3 = -(cartanSO7 t) 3 5
      simp only [c7_5_3, c7_3_5]; ring
    · change (cartanSO7 t) 6 3 = -(cartanSO7 t) 3 6
      simp only [c7_6_3, c7_3_6]; ring
  · fin_cases j
    · change (cartanSO7 t) 0 4 = -(cartanSO7 t) 4 0
      simp only [c7_0_4, c7_4_0]; ring
    · change (cartanSO7 t) 1 4 = -(cartanSO7 t) 4 1
      simp only [c7_1_4, c7_4_1]; ring
    · change (cartanSO7 t) 2 4 = -(cartanSO7 t) 4 2
      simp only [c7_2_4, c7_4_2]; ring
    · change (cartanSO7 t) 3 4 = -(cartanSO7 t) 4 3
      simp only [c7_3_4, c7_4_3]; ring
    · change (cartanSO7 t) 4 4 = -(cartanSO7 t) 4 4
      simp only [c7_4_4]; ring
    · change (cartanSO7 t) 5 4 = -(cartanSO7 t) 4 5
      simp only [c7_5_4, c7_4_5]; ring
    · change (cartanSO7 t) 6 4 = -(cartanSO7 t) 4 6
      simp only [c7_6_4, c7_4_6]; ring
  · fin_cases j
    · change (cartanSO7 t) 0 5 = -(cartanSO7 t) 5 0
      simp only [c7_0_5, c7_5_0]; ring
    · change (cartanSO7 t) 1 5 = -(cartanSO7 t) 5 1
      simp only [c7_1_5, c7_5_1]; ring
    · change (cartanSO7 t) 2 5 = -(cartanSO7 t) 5 2
      simp only [c7_2_5, c7_5_2]; ring
    · change (cartanSO7 t) 3 5 = -(cartanSO7 t) 5 3
      simp only [c7_3_5, c7_5_3]; ring
    · change (cartanSO7 t) 4 5 = -(cartanSO7 t) 5 4
      simp only [c7_4_5, c7_5_4]; ring
    · change (cartanSO7 t) 5 5 = -(cartanSO7 t) 5 5
      simp only [c7_5_5]; ring
    · change (cartanSO7 t) 6 5 = -(cartanSO7 t) 5 6
      simp only [c7_6_5, c7_5_6]; ring
  · fin_cases j
    · change (cartanSO7 t) 0 6 = -(cartanSO7 t) 6 0
      simp only [c7_0_6, c7_6_0]; ring
    · change (cartanSO7 t) 1 6 = -(cartanSO7 t) 6 1
      simp only [c7_1_6, c7_6_1]; ring
    · change (cartanSO7 t) 2 6 = -(cartanSO7 t) 6 2
      simp only [c7_2_6, c7_6_2]; ring
    · change (cartanSO7 t) 3 6 = -(cartanSO7 t) 6 3
      simp only [c7_3_6, c7_6_3]; ring
    · change (cartanSO7 t) 4 6 = -(cartanSO7 t) 6 4
      simp only [c7_4_6, c7_6_4]; ring
    · change (cartanSO7 t) 5 6 = -(cartanSO7 t) 6 5
      simp only [c7_5_6, c7_6_5]; ring
    · change (cartanSO7 t) 6 6 = -(cartanSO7 t) 6 6
      simp only [c7_6_6]; ring

theorem cart8_skew (lam : Fin 4 → Int) : IsSkew (cartanSO8 lam) := by
  apply skew_make
  intro i j
  fin_cases i
  · fin_cases j
    · change (cartanSO8 lam) 0 0 = -(cartanSO8 lam) 0 0
      simp only [c8_0_0]; ring
    · change (cartanSO8 lam) 1 0 = -(cartanSO8 lam) 0 1
      simp only [c8_1_0, c8_0_1]; ring
    · change (cartanSO8 lam) 2 0 = -(cartanSO8 lam) 0 2
      simp only [c8_2_0, c8_0_2]; ring
    · change (cartanSO8 lam) 3 0 = -(cartanSO8 lam) 0 3
      simp only [c8_3_0, c8_0_3]; ring
    · change (cartanSO8 lam) 4 0 = -(cartanSO8 lam) 0 4
      simp only [c8_4_0, c8_0_4]; ring
    · change (cartanSO8 lam) 5 0 = -(cartanSO8 lam) 0 5
      simp only [c8_5_0, c8_0_5]; ring
    · change (cartanSO8 lam) 6 0 = -(cartanSO8 lam) 0 6
      simp only [c8_6_0, c8_0_6]; ring
    · change (cartanSO8 lam) 7 0 = -(cartanSO8 lam) 0 7
      simp only [c8_7_0, c8_0_7]; ring
  · fin_cases j
    · change (cartanSO8 lam) 0 1 = -(cartanSO8 lam) 1 0
      simp only [c8_0_1, c8_1_0]
    · change (cartanSO8 lam) 1 1 = -(cartanSO8 lam) 1 1
      simp only [c8_1_1]; ring
    · change (cartanSO8 lam) 2 1 = -(cartanSO8 lam) 1 2
      simp only [c8_2_1, c8_1_2]; ring
    · change (cartanSO8 lam) 3 1 = -(cartanSO8 lam) 1 3
      simp only [c8_3_1, c8_1_3]; ring
    · change (cartanSO8 lam) 4 1 = -(cartanSO8 lam) 1 4
      simp only [c8_4_1, c8_1_4]; ring
    · change (cartanSO8 lam) 5 1 = -(cartanSO8 lam) 1 5
      simp only [c8_5_1, c8_1_5]; ring
    · change (cartanSO8 lam) 6 1 = -(cartanSO8 lam) 1 6
      simp only [c8_6_1, c8_1_6]; ring
    · change (cartanSO8 lam) 7 1 = -(cartanSO8 lam) 1 7
      simp only [c8_7_1, c8_1_7]; ring
  · fin_cases j
    · change (cartanSO8 lam) 0 2 = -(cartanSO8 lam) 2 0
      simp only [c8_0_2, c8_2_0]; ring
    · change (cartanSO8 lam) 1 2 = -(cartanSO8 lam) 2 1
      simp only [c8_1_2, c8_2_1]; ring
    · change (cartanSO8 lam) 2 2 = -(cartanSO8 lam) 2 2
      simp only [c8_2_2]; ring
    · change (cartanSO8 lam) 3 2 = -(cartanSO8 lam) 2 3
      simp only [c8_3_2, c8_2_3]; ring
    · change (cartanSO8 lam) 4 2 = -(cartanSO8 lam) 2 4
      simp only [c8_4_2, c8_2_4]; ring
    · change (cartanSO8 lam) 5 2 = -(cartanSO8 lam) 2 5
      simp only [c8_5_2, c8_2_5]; ring
    · change (cartanSO8 lam) 6 2 = -(cartanSO8 lam) 2 6
      simp only [c8_6_2, c8_2_6]; ring
    · change (cartanSO8 lam) 7 2 = -(cartanSO8 lam) 2 7
      simp only [c8_7_2, c8_2_7]; ring
  · fin_cases j
    · change (cartanSO8 lam) 0 3 = -(cartanSO8 lam) 3 0
      simp only [c8_0_3, c8_3_0]; ring
    · change (cartanSO8 lam) 1 3 = -(cartanSO8 lam) 3 1
      simp only [c8_1_3, c8_3_1]; ring
    · change (cartanSO8 lam) 2 3 = -(cartanSO8 lam) 3 2
      simp only [c8_2_3, c8_3_2]
    · change (cartanSO8 lam) 3 3 = -(cartanSO8 lam) 3 3
      simp only [c8_3_3]; ring
    · change (cartanSO8 lam) 4 3 = -(cartanSO8 lam) 3 4
      simp only [c8_4_3, c8_3_4]; ring
    · change (cartanSO8 lam) 5 3 = -(cartanSO8 lam) 3 5
      simp only [c8_5_3, c8_3_5]; ring
    · change (cartanSO8 lam) 6 3 = -(cartanSO8 lam) 3 6
      simp only [c8_6_3, c8_3_6]; ring
    · change (cartanSO8 lam) 7 3 = -(cartanSO8 lam) 3 7
      simp only [c8_7_3, c8_3_7]; ring
  · fin_cases j
    · change (cartanSO8 lam) 0 4 = -(cartanSO8 lam) 4 0
      simp only [c8_0_4, c8_4_0]; ring
    · change (cartanSO8 lam) 1 4 = -(cartanSO8 lam) 4 1
      simp only [c8_1_4, c8_4_1]; ring
    · change (cartanSO8 lam) 2 4 = -(cartanSO8 lam) 4 2
      simp only [c8_2_4, c8_4_2]; ring
    · change (cartanSO8 lam) 3 4 = -(cartanSO8 lam) 4 3
      simp only [c8_3_4, c8_4_3]; ring
    · change (cartanSO8 lam) 4 4 = -(cartanSO8 lam) 4 4
      simp only [c8_4_4]; ring
    · change (cartanSO8 lam) 5 4 = -(cartanSO8 lam) 4 5
      simp only [c8_5_4, c8_4_5]; ring
    · change (cartanSO8 lam) 6 4 = -(cartanSO8 lam) 4 6
      simp only [c8_6_4, c8_4_6]; ring
    · change (cartanSO8 lam) 7 4 = -(cartanSO8 lam) 4 7
      simp only [c8_7_4, c8_4_7]; ring
  · fin_cases j
    · change (cartanSO8 lam) 0 5 = -(cartanSO8 lam) 5 0
      simp only [c8_0_5, c8_5_0]; ring
    · change (cartanSO8 lam) 1 5 = -(cartanSO8 lam) 5 1
      simp only [c8_1_5, c8_5_1]; ring
    · change (cartanSO8 lam) 2 5 = -(cartanSO8 lam) 5 2
      simp only [c8_2_5, c8_5_2]; ring
    · change (cartanSO8 lam) 3 5 = -(cartanSO8 lam) 5 3
      simp only [c8_3_5, c8_5_3]; ring
    · change (cartanSO8 lam) 4 5 = -(cartanSO8 lam) 5 4
      simp only [c8_4_5, c8_5_4]
    · change (cartanSO8 lam) 5 5 = -(cartanSO8 lam) 5 5
      simp only [c8_5_5]; ring
    · change (cartanSO8 lam) 6 5 = -(cartanSO8 lam) 5 6
      simp only [c8_6_5, c8_5_6]; ring
    · change (cartanSO8 lam) 7 5 = -(cartanSO8 lam) 5 7
      simp only [c8_7_5, c8_5_7]; ring
  · fin_cases j
    · change (cartanSO8 lam) 0 6 = -(cartanSO8 lam) 6 0
      simp only [c8_0_6, c8_6_0]; ring
    · change (cartanSO8 lam) 1 6 = -(cartanSO8 lam) 6 1
      simp only [c8_1_6, c8_6_1]; ring
    · change (cartanSO8 lam) 2 6 = -(cartanSO8 lam) 6 2
      simp only [c8_2_6, c8_6_2]; ring
    · change (cartanSO8 lam) 3 6 = -(cartanSO8 lam) 6 3
      simp only [c8_3_6, c8_6_3]; ring
    · change (cartanSO8 lam) 4 6 = -(cartanSO8 lam) 6 4
      simp only [c8_4_6, c8_6_4]; ring
    · change (cartanSO8 lam) 5 6 = -(cartanSO8 lam) 6 5
      simp only [c8_5_6, c8_6_5]; ring
    · change (cartanSO8 lam) 6 6 = -(cartanSO8 lam) 6 6
      simp only [c8_6_6]; ring
    · change (cartanSO8 lam) 7 6 = -(cartanSO8 lam) 6 7
      simp only [c8_7_6, c8_6_7]; ring
  · fin_cases j
    · change (cartanSO8 lam) 0 7 = -(cartanSO8 lam) 7 0
      simp only [c8_0_7, c8_7_0]; ring
    · change (cartanSO8 lam) 1 7 = -(cartanSO8 lam) 7 1
      simp only [c8_1_7, c8_7_1]; ring
    · change (cartanSO8 lam) 2 7 = -(cartanSO8 lam) 7 2
      simp only [c8_2_7, c8_7_2]; ring
    · change (cartanSO8 lam) 3 7 = -(cartanSO8 lam) 7 3
      simp only [c8_3_7, c8_7_3]; ring
    · change (cartanSO8 lam) 4 7 = -(cartanSO8 lam) 7 4
      simp only [c8_4_7, c8_7_4]; ring
    · change (cartanSO8 lam) 5 7 = -(cartanSO8 lam) 7 5
      simp only [c8_5_7, c8_7_5]; ring
    · change (cartanSO8 lam) 6 7 = -(cartanSO8 lam) 7 6
      simp only [c8_6_7, c8_7_6]
    · change (cartanSO8 lam) 7 7 = -(cartanSO8 lam) 7 7
      simp only [c8_7_7]; ring

theorem emb_spin (X : Mat 7) : InSpin7 (spinEmb X) := by
  refine ⟨emb_skew X, ?_⟩
  intro i
  fin_cases i
  · change matTrace (matMul (cliffG 0) (spinEmb X)) = 0
    simp only [trg_0, emb_5_0, emb_4_1, emb_7_2, emb_6_3, emb_1_4, emb_0_5, emb_3_6, emb_2_7]; ring
  · change matTrace (matMul (cliffG 1) (spinEmb X)) = 0
    simp only [trg_1, emb_7_0, emb_6_1, emb_5_2, emb_4_3, emb_3_4, emb_2_5, emb_1_6, emb_0_7]; ring
  · change matTrace (matMul (cliffG 2) (spinEmb X)) = 0
    simp only [trg_2, emb_3_0, emb_2_1, emb_1_2, emb_0_3, emb_7_4, emb_6_5, emb_5_6, emb_4_7]; ring
  · change matTrace (matMul (cliffG 3) (spinEmb X)) = 0
    simp only [trg_3, emb_2_0, emb_3_1, emb_0_2, emb_1_3, emb_6_4, emb_7_5, emb_4_6, emb_5_7]; ring
  · change matTrace (matMul (cliffG 4) (spinEmb X)) = 0
    simp only [trg_4, emb_6_0, emb_7_1, emb_4_2, emb_5_3, emb_2_4, emb_3_5, emb_0_6, emb_1_7]; ring
  · change matTrace (matMul (cliffG 5) (spinEmb X)) = 0
    simp only [trg_5, emb_4_0, emb_5_1, emb_6_2, emb_7_3, emb_0_4, emb_1_5, emb_2_6, emb_3_7]; ring
  · change matTrace (matMul (cliffG 6) (spinEmb X)) = 0
    simp only [trg_6, emb_1_0, emb_0_1, emb_3_2, emb_2_3, emb_5_4, emb_4_5, emb_7_6, emb_6_7]; ring

theorem pe_0_1 (X : Mat 7) : spinProj (spinEmb X) 0 1 = matScale 8 X 0 1 := by
  simp only [proj_0_1, emb_2_0, emb_3_1, emb_0_2, emb_1_3, emb_6_4, emb_7_5, emb_4_6, emb_5_7, matScale]; ring

theorem pe_0_2 (X : Mat 7) : spinProj (spinEmb X) 0 2 = matScale 8 X 0 2 := by
  simp only [proj_0_2, emb_6_0, emb_7_1, emb_4_2, emb_5_3, emb_2_4, emb_3_5, emb_0_6, emb_1_7, matScale]; ring

theorem pe_0_3 (X : Mat 7) : spinProj (spinEmb X) 0 3 = matScale 8 X 0 3 := by
  simp only [proj_0_3, emb_7_0, emb_6_1, emb_5_2, emb_4_3, emb_3_4, emb_2_5, emb_1_6, emb_0_7, matScale]; ring

theorem pe_0_4 (X : Mat 7) : spinProj (spinEmb X) 0 4 = matScale 8 X 0 4 := by
  simp only [proj_0_4, emb_3_0, emb_2_1, emb_1_2, emb_0_3, emb_7_4, emb_6_5, emb_5_6, emb_4_7, matScale]; ring

theorem pe_0_5 (X : Mat 7) : spinProj (spinEmb X) 0 5 = matScale 8 X 0 5 := by
  simp only [proj_0_5, emb_1_0, emb_0_1, emb_3_2, emb_2_3, emb_5_4, emb_4_5, emb_7_6, emb_6_7, matScale]; ring

theorem pe_0_6 (X : Mat 7) : spinProj (spinEmb X) 0 6 = matScale 8 X 0 6 := by
  simp only [proj_0_6, emb_4_0, emb_5_1, emb_6_2, emb_7_3, emb_0_4, emb_1_5, emb_2_6, emb_3_7, matScale]; ring

theorem pe_1_2 (X : Mat 7) : spinProj (spinEmb X) 1 2 = matScale 8 X 1 2 := by
  simp only [proj_1_2, emb_4_0, emb_5_1, emb_6_2, emb_7_3, emb_0_4, emb_1_5, emb_2_6, emb_3_7, matScale]; ring

theorem pe_1_3 (X : Mat 7) : spinProj (spinEmb X) 1 3 = matScale 8 X 1 3 := by
  simp only [proj_1_3, emb_5_0, emb_4_1, emb_7_2, emb_6_3, emb_1_4, emb_0_5, emb_3_6, emb_2_7, matScale]; ring

theorem pe_1_4 (X : Mat 7) : spinProj (spinEmb X) 1 4 = matScale 8 X 1 4 := by
  simp only [proj_1_4, emb_1_0, emb_0_1, emb_3_2, emb_2_3, emb_5_4, emb_4_5, emb_7_6, emb_6_7, matScale]; ring

theorem pe_1_5 (X : Mat 7) : spinProj (spinEmb X) 1 5 = matScale 8 X 1 5 := by
  simp only [proj_1_5, emb_3_0, emb_2_1, emb_1_2, emb_0_3, emb_7_4, emb_6_5, emb_5_6, emb_4_7, matScale]; ring

theorem pe_1_6 (X : Mat 7) : spinProj (spinEmb X) 1 6 = matScale 8 X 1 6 := by
  simp only [proj_1_6, emb_6_0, emb_7_1, emb_4_2, emb_5_3, emb_2_4, emb_3_5, emb_0_6, emb_1_7, matScale]; ring

theorem pe_2_3 (X : Mat 7) : spinProj (spinEmb X) 2 3 = matScale 8 X 2 3 := by
  simp only [proj_2_3, emb_1_0, emb_0_1, emb_3_2, emb_2_3, emb_5_4, emb_4_5, emb_7_6, emb_6_7, matScale]; ring

theorem pe_2_4 (X : Mat 7) : spinProj (spinEmb X) 2 4 = matScale 8 X 2 4 := by
  simp only [proj_2_4, emb_5_0, emb_4_1, emb_7_2, emb_6_3, emb_1_4, emb_0_5, emb_3_6, emb_2_7, matScale]; ring

theorem pe_2_5 (X : Mat 7) : spinProj (spinEmb X) 2 5 = matScale 8 X 2 5 := by
  simp only [proj_2_5, emb_7_0, emb_6_1, emb_5_2, emb_4_3, emb_3_4, emb_2_5, emb_1_6, emb_0_7, matScale]; ring

theorem pe_2_6 (X : Mat 7) : spinProj (spinEmb X) 2 6 = matScale 8 X 2 6 := by
  simp only [proj_2_6, emb_2_0, emb_3_1, emb_0_2, emb_1_3, emb_6_4, emb_7_5, emb_4_6, emb_5_7, matScale]; ring

theorem pe_3_4 (X : Mat 7) : spinProj (spinEmb X) 3 4 = matScale 8 X 3 4 := by
  simp only [proj_3_4, emb_4_0, emb_5_1, emb_6_2, emb_7_3, emb_0_4, emb_1_5, emb_2_6, emb_3_7, matScale]; ring

theorem pe_3_5 (X : Mat 7) : spinProj (spinEmb X) 3 5 = matScale 8 X 3 5 := by
  simp only [proj_3_5, emb_6_0, emb_7_1, emb_4_2, emb_5_3, emb_2_4, emb_3_5, emb_0_6, emb_1_7, matScale]; ring

theorem pe_3_6 (X : Mat 7) : spinProj (spinEmb X) 3 6 = matScale 8 X 3 6 := by
  simp only [proj_3_6, emb_3_0, emb_2_1, emb_1_2, emb_0_3, emb_7_4, emb_6_5, emb_5_6, emb_4_7, matScale]; ring

theorem pe_4_5 (X : Mat 7) : spinProj (spinEmb X) 4 5 = matScale 8 X 4 5 := by
  simp only [proj_4_5, emb_2_0, emb_3_1, emb_0_2, emb_1_3, emb_6_4, emb_7_5, emb_4_6, emb_5_7, matScale]; ring

theorem pe_4_6 (X : Mat 7) : spinProj (spinEmb X) 4 6 = matScale 8 X 4 6 := by
  simp only [proj_4_6, emb_7_0, emb_6_1, emb_5_2, emb_4_3, emb_3_4, emb_2_5, emb_1_6, emb_0_7, matScale]; ring

theorem pe_5_6 (X : Mat 7) : spinProj (spinEmb X) 5 6 = matScale 8 X 5 6 := by
  simp only [proj_5_6, emb_5_0, emb_4_1, emb_7_2, emb_6_3, emb_1_4, emb_0_5, emb_3_6, emb_2_7, matScale]; ring

theorem proj_emb (X : Mat 7) (hX : IsSkew X) : spinProj (spinEmb X) = matScale 8 X := by
  apply eq_of_upper (proj_skew _) ((skew_scale_iff (by decide : (8 : Int) ≠ 0) X).2 hX)
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 7) < 0)) hij).elim
    · exact pe_0_1 X
    · exact pe_0_2 X
    · exact pe_0_3 X
    · exact pe_0_4 X
    · exact pe_0_5 X
    · exact pe_0_6 X
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 7) < 1)) hij).elim
    · exact pe_1_2 X
    · exact pe_1_3 X
    · exact pe_1_4 X
    · exact pe_1_5 X
    · exact pe_1_6 X
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 7) < 2)) hij).elim
    · exact pe_2_3 X
    · exact pe_2_4 X
    · exact pe_2_5 X
    · exact pe_2_6 X
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 7) < 3)) hij).elim
    · exact pe_3_4 X
    · exact pe_3_5 X
    · exact pe_3_6 X
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 4)) hij).elim
    · exact pe_4_5 X
    · exact pe_4_6 X
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 5)) hij).elim
    · exact pe_5_6 X
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 6)) hij).elim

theorem eb_0_1 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 0 1 = matScale 2 (spinEmb (matBracket X Y)) 0 1 := by
  simp only [br8, matScale, emb_0_0, emb_0_1, emb_0_2, emb_0_3, emb_0_4, emb_0_5, emb_0_6, emb_0_7, emb_1_1, emb_2_1, emb_3_1, emb_4_1, emb_5_1, emb_6_1, emb_7_1, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_get hX 5 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_get hY 5 6]
  ring

theorem eb_0_2 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 0 2 = matScale 2 (spinEmb (matBracket X Y)) 0 2 := by
  simp only [br8, matScale, emb_0_0, emb_0_1, emb_0_2, emb_0_3, emb_0_4, emb_0_5, emb_0_6, emb_0_7, emb_1_2, emb_2_2, emb_3_2, emb_4_2, emb_5_2, emb_6_2, emb_7_2, br7]
  simp only [skew_diag hX 0, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_get hX 1 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 1 5, skew_diag hX 5, skew_get hX 1 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_get hY 1 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 1 5, skew_diag hY 5, skew_get hY 1 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_0_3 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 0 3 = matScale 2 (spinEmb (matBracket X Y)) 0 3 := by
  simp only [br8, matScale, emb_0_0, emb_0_1, emb_0_2, emb_0_3, emb_0_4, emb_0_5, emb_0_6, emb_0_7, emb_1_3, emb_2_3, emb_3_3, emb_4_3, emb_5_3, emb_6_3, emb_7_3, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_diag hX 4, skew_get hX 4 5, skew_diag hX 5, skew_get hX 4 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_diag hY 4, skew_get hY 4 5, skew_diag hY 5, skew_get hY 4 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_0_4 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 0 4 = matScale 2 (spinEmb (matBracket X Y)) 0 4 := by
  simp only [br8, matScale, emb_0_0, emb_0_1, emb_0_2, emb_0_3, emb_0_4, emb_0_5, emb_0_6, emb_0_7, emb_1_4, emb_2_4, emb_3_4, emb_4_4, emb_5_4, emb_6_4, emb_7_4, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_diag hX 4, skew_get hX 2 5, skew_get hX 4 5, skew_get hX 2 6, skew_get hX 4 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_diag hY 4, skew_get hY 2 5, skew_get hY 4 5, skew_get hY 2 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_0_5 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 0 5 = matScale 2 (spinEmb (matBracket X Y)) 0 5 := by
  simp only [br8, matScale, emb_0_0, emb_0_1, emb_0_2, emb_0_3, emb_0_4, emb_0_5, emb_0_6, emb_0_7, emb_1_5, emb_2_5, emb_3_5, emb_4_5, emb_5_5, emb_6_5, emb_7_5, br7]
  simp only [skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 0 5, skew_get hX 1 5, skew_get hX 2 5, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_diag hX 6, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 0 5, skew_get hY 1 5, skew_get hY 2 5, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_0_6 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 0 6 = matScale 2 (spinEmb (matBracket X Y)) 0 6 := by
  simp only [br8, matScale, emb_0_0, emb_0_1, emb_0_2, emb_0_3, emb_0_4, emb_0_5, emb_0_6, emb_0_7, emb_1_6, emb_2_6, emb_3_6, emb_4_6, emb_5_6, emb_6_6, emb_7_6, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_get hX 2 5, skew_diag hX 5, skew_get hX 2 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_get hY 2 5, skew_diag hY 5, skew_get hY 2 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_0_7 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 0 7 = matScale 2 (spinEmb (matBracket X Y)) 0 7 := by
  simp only [br8, matScale, emb_0_0, emb_0_1, emb_0_2, emb_0_3, emb_0_4, emb_0_5, emb_0_6, emb_0_7, emb_1_7, emb_2_7, emb_3_7, emb_4_7, emb_5_7, emb_6_7, emb_7_7, br7]
  simp only [skew_diag hX 0, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_1_2 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 1 2 = matScale 2 (spinEmb (matBracket X Y)) 1 2 := by
  simp only [br8, matScale, emb_1_0, emb_1_1, emb_1_2, emb_1_3, emb_1_4, emb_1_5, emb_1_6, emb_1_7, emb_0_2, emb_2_2, emb_3_2, emb_4_2, emb_5_2, emb_6_2, emb_7_2, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_diag hX 4, skew_get hX 4 5, skew_diag hX 5, skew_get hX 4 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_diag hY 4, skew_get hY 4 5, skew_diag hY 5, skew_get hY 4 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_1_3 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 1 3 = matScale 2 (spinEmb (matBracket X Y)) 1 3 := by
  simp only [br8, matScale, emb_1_0, emb_1_1, emb_1_2, emb_1_3, emb_1_4, emb_1_5, emb_1_6, emb_1_7, emb_0_3, emb_2_3, emb_3_3, emb_4_3, emb_5_3, emb_6_3, emb_7_3, br7]
  simp only [skew_diag hX 0, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_get hX 1 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 1 5, skew_diag hX 5, skew_get hX 1 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_get hY 1 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 1 5, skew_diag hY 5, skew_get hY 1 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_1_4 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 1 4 = matScale 2 (spinEmb (matBracket X Y)) 1 4 := by
  simp only [br8, matScale, emb_1_0, emb_1_1, emb_1_2, emb_1_3, emb_1_4, emb_1_5, emb_1_6, emb_1_7, emb_0_4, emb_2_4, emb_3_4, emb_4_4, emb_5_4, emb_6_4, emb_7_4, br7]
  simp only [skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 0 5, skew_get hX 1 5, skew_get hX 2 5, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_diag hX 6, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 0 5, skew_get hY 1 5, skew_get hY 2 5, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_1_5 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 1 5 = matScale 2 (spinEmb (matBracket X Y)) 1 5 := by
  simp only [br8, matScale, emb_1_0, emb_1_1, emb_1_2, emb_1_3, emb_1_4, emb_1_5, emb_1_6, emb_1_7, emb_0_5, emb_2_5, emb_3_5, emb_4_5, emb_5_5, emb_6_5, emb_7_5, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_diag hX 4, skew_get hX 2 5, skew_get hX 4 5, skew_get hX 2 6, skew_get hX 4 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_diag hY 4, skew_get hY 2 5, skew_get hY 4 5, skew_get hY 2 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_1_6 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 1 6 = matScale 2 (spinEmb (matBracket X Y)) 1 6 := by
  simp only [br8, matScale, emb_1_0, emb_1_1, emb_1_2, emb_1_3, emb_1_4, emb_1_5, emb_1_6, emb_1_7, emb_0_6, emb_2_6, emb_3_6, emb_4_6, emb_5_6, emb_6_6, emb_7_6, br7]
  simp only [skew_diag hX 0, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_1_7 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 1 7 = matScale 2 (spinEmb (matBracket X Y)) 1 7 := by
  simp only [br8, matScale, emb_1_0, emb_1_1, emb_1_2, emb_1_3, emb_1_4, emb_1_5, emb_1_6, emb_1_7, emb_0_7, emb_2_7, emb_3_7, emb_4_7, emb_5_7, emb_6_7, emb_7_7, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_get hX 2 5, skew_diag hX 5, skew_get hX 2 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_get hY 2 5, skew_diag hY 5, skew_get hY 2 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_2_3 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 2 3 = matScale 2 (spinEmb (matBracket X Y)) 2 3 := by
  simp only [br8, matScale, emb_2_0, emb_2_1, emb_2_2, emb_2_3, emb_2_4, emb_2_5, emb_2_6, emb_2_7, emb_0_3, emb_1_3, emb_3_3, emb_4_3, emb_5_3, emb_6_3, emb_7_3, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_get hX 5 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_get hY 5 6]
  ring

theorem eb_2_4 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 2 4 = matScale 2 (spinEmb (matBracket X Y)) 2 4 := by
  simp only [br8, matScale, emb_2_0, emb_2_1, emb_2_2, emb_2_3, emb_2_4, emb_2_5, emb_2_6, emb_2_7, emb_0_4, emb_1_4, emb_3_4, emb_4_4, emb_5_4, emb_6_4, emb_7_4, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_get hX 2 5, skew_diag hX 5, skew_get hX 2 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_get hY 2 5, skew_diag hY 5, skew_get hY 2 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_2_5 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 2 5 = matScale 2 (spinEmb (matBracket X Y)) 2 5 := by
  simp only [br8, matScale, emb_2_0, emb_2_1, emb_2_2, emb_2_3, emb_2_4, emb_2_5, emb_2_6, emb_2_7, emb_0_5, emb_1_5, emb_3_5, emb_4_5, emb_5_5, emb_6_5, emb_7_5, br7]
  simp only [skew_diag hX 0, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_2_6 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 2 6 = matScale 2 (spinEmb (matBracket X Y)) 2 6 := by
  simp only [br8, matScale, emb_2_0, emb_2_1, emb_2_2, emb_2_3, emb_2_4, emb_2_5, emb_2_6, emb_2_7, emb_0_6, emb_1_6, emb_3_6, emb_4_6, emb_5_6, emb_6_6, emb_7_6, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_diag hX 4, skew_get hX 2 5, skew_get hX 4 5, skew_get hX 2 6, skew_get hX 4 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_diag hY 4, skew_get hY 2 5, skew_get hY 4 5, skew_get hY 2 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_2_7 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 2 7 = matScale 2 (spinEmb (matBracket X Y)) 2 7 := by
  simp only [br8, matScale, emb_2_0, emb_2_1, emb_2_2, emb_2_3, emb_2_4, emb_2_5, emb_2_6, emb_2_7, emb_0_7, emb_1_7, emb_3_7, emb_4_7, emb_5_7, emb_6_7, emb_7_7, br7]
  simp only [skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 0 5, skew_get hX 1 5, skew_get hX 2 5, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_diag hX 6, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 0 5, skew_get hY 1 5, skew_get hY 2 5, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_3_4 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 3 4 = matScale 2 (spinEmb (matBracket X Y)) 3 4 := by
  simp only [br8, matScale, emb_3_0, emb_3_1, emb_3_2, emb_3_3, emb_3_4, emb_3_5, emb_3_6, emb_3_7, emb_0_4, emb_1_4, emb_2_4, emb_4_4, emb_5_4, emb_6_4, emb_7_4, br7]
  simp only [skew_diag hX 0, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_3_5 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 3 5 = matScale 2 (spinEmb (matBracket X Y)) 3 5 := by
  simp only [br8, matScale, emb_3_0, emb_3_1, emb_3_2, emb_3_3, emb_3_4, emb_3_5, emb_3_6, emb_3_7, emb_0_5, emb_1_5, emb_2_5, emb_4_5, emb_5_5, emb_6_5, emb_7_5, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_get hX 2 5, skew_diag hX 5, skew_get hX 2 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_get hY 2 5, skew_diag hY 5, skew_get hY 2 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_3_6 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 3 6 = matScale 2 (spinEmb (matBracket X Y)) 3 6 := by
  simp only [br8, matScale, emb_3_0, emb_3_1, emb_3_2, emb_3_3, emb_3_4, emb_3_5, emb_3_6, emb_3_7, emb_0_6, emb_1_6, emb_2_6, emb_4_6, emb_5_6, emb_6_6, emb_7_6, br7]
  simp only [skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 0 5, skew_get hX 1 5, skew_get hX 2 5, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_diag hX 6, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 0 5, skew_get hY 1 5, skew_get hY 2 5, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_3_7 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 3 7 = matScale 2 (spinEmb (matBracket X Y)) 3 7 := by
  simp only [br8, matScale, emb_3_0, emb_3_1, emb_3_2, emb_3_3, emb_3_4, emb_3_5, emb_3_6, emb_3_7, emb_0_7, emb_1_7, emb_2_7, emb_4_7, emb_5_7, emb_6_7, emb_7_7, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_diag hX 2, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_get hX 2 4, skew_diag hX 4, skew_get hX 2 5, skew_get hX 4 5, skew_get hX 2 6, skew_get hX 4 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_diag hY 2, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_get hY 2 4, skew_diag hY 4, skew_get hY 2 5, skew_get hY 4 5, skew_get hY 2 6, skew_get hY 4 6, skew_diag hY 6]
  ring

theorem eb_4_5 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 4 5 = matScale 2 (spinEmb (matBracket X Y)) 4 5 := by
  simp only [br8, matScale, emb_4_0, emb_4_1, emb_4_2, emb_4_3, emb_4_4, emb_4_5, emb_4_6, emb_4_7, emb_0_5, emb_1_5, emb_2_5, emb_3_5, emb_5_5, emb_6_5, emb_7_5, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_get hX 5 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_get hY 5 6]
  ring

theorem eb_4_6 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 4 6 = matScale 2 (spinEmb (matBracket X Y)) 4 6 := by
  simp only [br8, matScale, emb_4_0, emb_4_1, emb_4_2, emb_4_3, emb_4_4, emb_4_5, emb_4_6, emb_4_7, emb_0_6, emb_1_6, emb_2_6, emb_3_6, emb_5_6, emb_6_6, emb_7_6, br7]
  simp only [skew_diag hX 0, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_get hX 1 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 1 5, skew_diag hX 5, skew_get hX 1 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_get hY 1 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 1 5, skew_diag hY 5, skew_get hY 1 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_4_7 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 4 7 = matScale 2 (spinEmb (matBracket X Y)) 4 7 := by
  simp only [br8, matScale, emb_4_0, emb_4_1, emb_4_2, emb_4_3, emb_4_4, emb_4_5, emb_4_6, emb_4_7, emb_0_7, emb_1_7, emb_2_7, emb_3_7, emb_5_7, emb_6_7, emb_7_7, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_diag hX 4, skew_get hX 4 5, skew_diag hX 5, skew_get hX 4 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_diag hY 4, skew_get hY 4 5, skew_diag hY 5, skew_get hY 4 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_5_6 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 5 6 = matScale 2 (spinEmb (matBracket X Y)) 5 6 := by
  simp only [br8, matScale, emb_5_0, emb_5_1, emb_5_2, emb_5_3, emb_5_4, emb_5_5, emb_5_6, emb_5_7, emb_0_6, emb_1_6, emb_2_6, emb_3_6, emb_4_6, emb_6_6, emb_7_6, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 3, skew_get hX 1 3, skew_get hX 2 3, skew_diag hX 3, skew_diag hX 4, skew_get hX 4 5, skew_diag hX 5, skew_get hX 4 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 3, skew_get hY 1 3, skew_get hY 2 3, skew_diag hY 3, skew_diag hY 4, skew_get hY 4 5, skew_diag hY 5, skew_get hY 4 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_5_7 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 5 7 = matScale 2 (spinEmb (matBracket X Y)) 5 7 := by
  simp only [br8, matScale, emb_5_0, emb_5_1, emb_5_2, emb_5_3, emb_5_4, emb_5_5, emb_5_6, emb_5_7, emb_0_7, emb_1_7, emb_2_7, emb_3_7, emb_4_7, emb_6_7, emb_7_7, br7]
  simp only [skew_diag hX 0, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_get hX 1 3, skew_get hX 0 4, skew_get hX 1 4, skew_get hX 2 4, skew_get hX 3 4, skew_diag hX 4, skew_get hX 1 5, skew_diag hX 5, skew_get hX 1 6, skew_get hX 5 6, skew_diag hX 6, skew_diag hY 0, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_get hY 1 3, skew_get hY 0 4, skew_get hY 1 4, skew_get hY 2 4, skew_get hY 3 4, skew_diag hY 4, skew_get hY 1 5, skew_diag hY 5, skew_get hY 1 6, skew_get hY 5 6, skew_diag hY 6]
  ring

theorem eb_6_7 (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) 6 7 = matScale 2 (spinEmb (matBracket X Y)) 6 7 := by
  simp only [br8, matScale, emb_6_0, emb_6_1, emb_6_2, emb_6_3, emb_6_4, emb_6_5, emb_6_6, emb_6_7, emb_0_7, emb_1_7, emb_2_7, emb_3_7, emb_4_7, emb_5_7, emb_7_7, br7]
  simp only [skew_diag hX 0, skew_get hX 0 1, skew_diag hX 1, skew_get hX 0 2, skew_get hX 1 2, skew_diag hX 2, skew_diag hX 3, skew_get hX 3 4, skew_diag hX 4, skew_get hX 3 5, skew_get hX 4 5, skew_diag hX 5, skew_get hX 3 6, skew_get hX 4 6, skew_get hX 5 6, skew_diag hY 0, skew_get hY 0 1, skew_diag hY 1, skew_get hY 0 2, skew_get hY 1 2, skew_diag hY 2, skew_diag hY 3, skew_get hY 3 4, skew_diag hY 4, skew_get hY 3 5, skew_get hY 4 5, skew_diag hY 5, skew_get hY 3 6, skew_get hY 4 6, skew_get hY 5 6]
  ring

theorem emb_bracket (X Y : Mat 7) (hX : IsSkew X) (hY : IsSkew Y) : matBracket (spinEmb X) (spinEmb Y) = matScale 2 (spinEmb (matBracket X Y)) := by
  apply eq_of_upper (skew_bracket (emb_skew X) (emb_skew Y)) ((skew_scale_iff (by decide : (2 : Int) ≠ 0) _).2 (emb_skew _))
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
    · exact eb_0_1 X Y hX hY
    · exact eb_0_2 X Y hX hY
    · exact eb_0_3 X Y hX hY
    · exact eb_0_4 X Y hX hY
    · exact eb_0_5 X Y hX hY
    · exact eb_0_6 X Y hX hY
    · exact eb_0_7 X Y hX hY
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
    · exact eb_1_2 X Y hX hY
    · exact eb_1_3 X Y hX hY
    · exact eb_1_4 X Y hX hY
    · exact eb_1_5 X Y hX hY
    · exact eb_1_6 X Y hX hY
    · exact eb_1_7 X Y hX hY
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
    · exact eb_2_3 X Y hX hY
    · exact eb_2_4 X Y hX hY
    · exact eb_2_5 X Y hX hY
    · exact eb_2_6 X Y hX hY
    · exact eb_2_7 X Y hX hY
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
    · exact eb_3_4 X Y hX hY
    · exact eb_3_5 X Y hX hY
    · exact eb_3_6 X Y hX hY
    · exact eb_3_7 X Y hX hY
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
    · exact eb_4_5 X Y hX hY
    · exact eb_4_6 X Y hX hY
    · exact eb_4_7 X Y hX hY
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
    · exact eb_5_6 X Y hX hY
    · exact eb_5_7 X Y hX hY
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
    · exact eb_6_7 X Y hX hY
  · fin_cases j
    · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim

theorem dec_0_1 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 0 1 = matAdd (spinEmb (spinProj A)) (perpProj A) 0 1 := by
  simp only [matScale, matAdd, emb_0_1, perp_0_1, proj_0_5, proj_1_4, proj_2_3, trg_6]
  simp only [skew_get hA 0 1, skew_get hA 2 3, skew_get hA 4 5, skew_get hA 6 7]
  ring

theorem dec_0_2 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 0 2 = matAdd (spinEmb (spinProj A)) (perpProj A) 0 2 := by
  simp only [matScale, matAdd, emb_0_2, perp_0_2, proj_0_1, proj_2_6, proj_4_5, trg_3]
  simp only [skew_get hA 0 2, skew_get hA 1 3, skew_get hA 4 6, skew_get hA 5 7]
  ring

theorem dec_0_3 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 0 3 = matAdd (spinEmb (spinProj A)) (perpProj A) 0 3 := by
  simp only [matScale, matAdd, emb_0_3, perp_0_3, proj_0_4, proj_1_5, proj_3_6, trg_2]
  simp only [skew_get hA 1 2, skew_get hA 0 3, skew_get hA 5 6, skew_get hA 4 7]
  ring

theorem dec_0_4 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 0 4 = matAdd (spinEmb (spinProj A)) (perpProj A) 0 4 := by
  simp only [matScale, matAdd, emb_0_4, perp_0_4, proj_0_6, proj_1_2, proj_3_4, trg_5]
  simp only [skew_get hA 0 4, skew_get hA 1 5, skew_get hA 2 6, skew_get hA 3 7]
  ring

theorem dec_0_5 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 0 5 = matAdd (spinEmb (spinProj A)) (perpProj A) 0 5 := by
  simp only [matScale, matAdd, emb_0_5, perp_0_5, proj_1_3, proj_2_4, proj_5_6, trg_0]
  simp only [skew_get hA 1 4, skew_get hA 0 5, skew_get hA 3 6, skew_get hA 2 7]
  ring

theorem dec_0_6 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 0 6 = matAdd (spinEmb (spinProj A)) (perpProj A) 0 6 := by
  simp only [matScale, matAdd, emb_0_6, perp_0_6, proj_0_2, proj_1_6, proj_3_5, trg_4]
  simp only [skew_get hA 2 4, skew_get hA 3 5, skew_get hA 0 6, skew_get hA 1 7]
  ring

theorem dec_0_7 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 0 7 = matAdd (spinEmb (spinProj A)) (perpProj A) 0 7 := by
  simp only [matScale, matAdd, emb_0_7, perp_0_7, proj_0_3, proj_2_5, proj_4_6, trg_1]
  simp only [skew_get hA 3 4, skew_get hA 2 5, skew_get hA 1 6, skew_get hA 0 7]
  ring

theorem dec_1_2 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 1 2 = matAdd (spinEmb (spinProj A)) (perpProj A) 1 2 := by
  simp only [matScale, matAdd, emb_1_2, perp_1_2, proj_0_4, proj_1_5, proj_3_6, trg_2]
  simp only [skew_get hA 1 2, skew_get hA 0 3, skew_get hA 5 6, skew_get hA 4 7]
  ring

theorem dec_1_3 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 1 3 = matAdd (spinEmb (spinProj A)) (perpProj A) 1 3 := by
  simp only [matScale, matAdd, emb_1_3, perp_1_3, proj_0_1, proj_2_6, proj_4_5, trg_3]
  simp only [skew_get hA 0 2, skew_get hA 1 3, skew_get hA 4 6, skew_get hA 5 7]
  ring

theorem dec_1_4 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 1 4 = matAdd (spinEmb (spinProj A)) (perpProj A) 1 4 := by
  simp only [matScale, matAdd, emb_1_4, perp_1_4, proj_1_3, proj_2_4, proj_5_6, trg_0]
  simp only [skew_get hA 1 4, skew_get hA 0 5, skew_get hA 3 6, skew_get hA 2 7]
  ring

theorem dec_1_5 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 1 5 = matAdd (spinEmb (spinProj A)) (perpProj A) 1 5 := by
  simp only [matScale, matAdd, emb_1_5, perp_1_5, proj_0_6, proj_1_2, proj_3_4, trg_5]
  simp only [skew_get hA 0 4, skew_get hA 1 5, skew_get hA 2 6, skew_get hA 3 7]
  ring

theorem dec_1_6 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 1 6 = matAdd (spinEmb (spinProj A)) (perpProj A) 1 6 := by
  simp only [matScale, matAdd, emb_1_6, perp_1_6, proj_0_3, proj_2_5, proj_4_6, trg_1]
  simp only [skew_get hA 3 4, skew_get hA 2 5, skew_get hA 1 6, skew_get hA 0 7]
  ring

theorem dec_1_7 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 1 7 = matAdd (spinEmb (spinProj A)) (perpProj A) 1 7 := by
  simp only [matScale, matAdd, emb_1_7, perp_1_7, proj_0_2, proj_1_6, proj_3_5, trg_4]
  simp only [skew_get hA 2 4, skew_get hA 3 5, skew_get hA 0 6, skew_get hA 1 7]
  ring

theorem dec_2_3 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 2 3 = matAdd (spinEmb (spinProj A)) (perpProj A) 2 3 := by
  simp only [matScale, matAdd, emb_2_3, perp_2_3, proj_0_5, proj_1_4, proj_2_3, trg_6]
  simp only [skew_get hA 0 1, skew_get hA 2 3, skew_get hA 4 5, skew_get hA 6 7]
  ring

theorem dec_2_4 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 2 4 = matAdd (spinEmb (spinProj A)) (perpProj A) 2 4 := by
  simp only [matScale, matAdd, emb_2_4, perp_2_4, proj_0_2, proj_1_6, proj_3_5, trg_4]
  simp only [skew_get hA 2 4, skew_get hA 3 5, skew_get hA 0 6, skew_get hA 1 7]
  ring

theorem dec_2_5 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 2 5 = matAdd (spinEmb (spinProj A)) (perpProj A) 2 5 := by
  simp only [matScale, matAdd, emb_2_5, perp_2_5, proj_0_3, proj_2_5, proj_4_6, trg_1]
  simp only [skew_get hA 3 4, skew_get hA 2 5, skew_get hA 1 6, skew_get hA 0 7]
  ring

theorem dec_2_6 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 2 6 = matAdd (spinEmb (spinProj A)) (perpProj A) 2 6 := by
  simp only [matScale, matAdd, emb_2_6, perp_2_6, proj_0_6, proj_1_2, proj_3_4, trg_5]
  simp only [skew_get hA 0 4, skew_get hA 1 5, skew_get hA 2 6, skew_get hA 3 7]
  ring

theorem dec_2_7 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 2 7 = matAdd (spinEmb (spinProj A)) (perpProj A) 2 7 := by
  simp only [matScale, matAdd, emb_2_7, perp_2_7, proj_1_3, proj_2_4, proj_5_6, trg_0]
  simp only [skew_get hA 1 4, skew_get hA 0 5, skew_get hA 3 6, skew_get hA 2 7]
  ring

theorem dec_3_4 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 3 4 = matAdd (spinEmb (spinProj A)) (perpProj A) 3 4 := by
  simp only [matScale, matAdd, emb_3_4, perp_3_4, proj_0_3, proj_2_5, proj_4_6, trg_1]
  simp only [skew_get hA 3 4, skew_get hA 2 5, skew_get hA 1 6, skew_get hA 0 7]
  ring

theorem dec_3_5 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 3 5 = matAdd (spinEmb (spinProj A)) (perpProj A) 3 5 := by
  simp only [matScale, matAdd, emb_3_5, perp_3_5, proj_0_2, proj_1_6, proj_3_5, trg_4]
  simp only [skew_get hA 2 4, skew_get hA 3 5, skew_get hA 0 6, skew_get hA 1 7]
  ring

theorem dec_3_6 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 3 6 = matAdd (spinEmb (spinProj A)) (perpProj A) 3 6 := by
  simp only [matScale, matAdd, emb_3_6, perp_3_6, proj_1_3, proj_2_4, proj_5_6, trg_0]
  simp only [skew_get hA 1 4, skew_get hA 0 5, skew_get hA 3 6, skew_get hA 2 7]
  ring

theorem dec_3_7 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 3 7 = matAdd (spinEmb (spinProj A)) (perpProj A) 3 7 := by
  simp only [matScale, matAdd, emb_3_7, perp_3_7, proj_0_6, proj_1_2, proj_3_4, trg_5]
  simp only [skew_get hA 0 4, skew_get hA 1 5, skew_get hA 2 6, skew_get hA 3 7]
  ring

theorem dec_4_5 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 4 5 = matAdd (spinEmb (spinProj A)) (perpProj A) 4 5 := by
  simp only [matScale, matAdd, emb_4_5, perp_4_5, proj_0_5, proj_1_4, proj_2_3, trg_6]
  simp only [skew_get hA 0 1, skew_get hA 2 3, skew_get hA 4 5, skew_get hA 6 7]
  ring

theorem dec_4_6 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 4 6 = matAdd (spinEmb (spinProj A)) (perpProj A) 4 6 := by
  simp only [matScale, matAdd, emb_4_6, perp_4_6, proj_0_1, proj_2_6, proj_4_5, trg_3]
  simp only [skew_get hA 0 2, skew_get hA 1 3, skew_get hA 4 6, skew_get hA 5 7]
  ring

theorem dec_4_7 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 4 7 = matAdd (spinEmb (spinProj A)) (perpProj A) 4 7 := by
  simp only [matScale, matAdd, emb_4_7, perp_4_7, proj_0_4, proj_1_5, proj_3_6, trg_2]
  simp only [skew_get hA 1 2, skew_get hA 0 3, skew_get hA 5 6, skew_get hA 4 7]
  ring

theorem dec_5_6 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 5 6 = matAdd (spinEmb (spinProj A)) (perpProj A) 5 6 := by
  simp only [matScale, matAdd, emb_5_6, perp_5_6, proj_0_4, proj_1_5, proj_3_6, trg_2]
  simp only [skew_get hA 1 2, skew_get hA 0 3, skew_get hA 5 6, skew_get hA 4 7]
  ring

theorem dec_5_7 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 5 7 = matAdd (spinEmb (spinProj A)) (perpProj A) 5 7 := by
  simp only [matScale, matAdd, emb_5_7, perp_5_7, proj_0_1, proj_2_6, proj_4_5, trg_3]
  simp only [skew_get hA 0 2, skew_get hA 1 3, skew_get hA 4 6, skew_get hA 5 7]
  ring

theorem dec_6_7 (A : Mat 8) (hA : IsSkew A) : matScale 8 A 6 7 = matAdd (spinEmb (spinProj A)) (perpProj A) 6 7 := by
  simp only [matScale, matAdd, emb_6_7, perp_6_7, proj_0_5, proj_1_4, proj_2_3, trg_6]
  simp only [skew_get hA 0 1, skew_get hA 2 3, skew_get hA 4 5, skew_get hA 6 7]
  ring

theorem decomp (A : Mat 8) (hA : IsSkew A) : matScale 8 A = matAdd (spinEmb (spinProj A)) (perpProj A) := by
  apply eq_of_upper ((skew_scale_iff (by decide : (8 : Int) ≠ 0) A).2 hA) (skew_add (emb_skew _) (perp_skew _))
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
    · exact dec_0_1 A hA
    · exact dec_0_2 A hA
    · exact dec_0_3 A hA
    · exact dec_0_4 A hA
    · exact dec_0_5 A hA
    · exact dec_0_6 A hA
    · exact dec_0_7 A hA
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
    · exact dec_1_2 A hA
    · exact dec_1_3 A hA
    · exact dec_1_4 A hA
    · exact dec_1_5 A hA
    · exact dec_1_6 A hA
    · exact dec_1_7 A hA
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
    · exact dec_2_3 A hA
    · exact dec_2_4 A hA
    · exact dec_2_5 A hA
    · exact dec_2_6 A hA
    · exact dec_2_7 A hA
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
    · exact dec_3_4 A hA
    · exact dec_3_5 A hA
    · exact dec_3_6 A hA
    · exact dec_3_7 A hA
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
    · exact dec_4_5 A hA
    · exact dec_4_6 A hA
    · exact dec_4_7 A hA
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
    · exact dec_5_6 A hA
    · exact dec_5_7 A hA
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
    · exact dec_6_7 A hA
  · fin_cases j
    · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim

theorem spin_iff_decomp (A : Mat 8) (hA : IsSkew A) :
    InSpin7 A ↔ matScale 8 A = spinEmb (spinProj A) := by
  constructor
  · intro h
    have hp : perpProj A = matZero := by
      funext i j
      unfold perpProj matZero
      simp only [h.2, neg_zero, zero_mul, sum7, add_zero]
    rw [decomp A hA, hp]
    funext i j
    exact add_zero _
  · intro h
    apply (spin_scale_iff (by decide : (8 : Int) ≠ 0) A).1
    rw [h]
    exact emb_spin _

theorem spin_bracket (A B : Mat 8) (hA : InSpin7 A) (hB : InSpin7 B) :
    InSpin7 (matBracket A B) := by
  have ha := (spin_iff_decomp A hA.1).1 hA
  have hb := (spin_iff_decomp B hB.1).1 hB
  have hh : matBracket (matScale 8 A) (matScale 8 B) = matScale 64 (matBracket A B) := by
    rw [bracket_scale_left, bracket_scale_right, scale_scale]
    rfl
  rw [ha, hb, emb_bracket _ _ (proj_skew A) (proj_skew B)] at hh
  apply (spin_scale_iff (by decide : (64 : Int) ≠ 0) _).1
  rw [← hh]
  exact (spin_scale_iff (by decide : (2 : Int) ≠ 0) _).2 (emb_spin _)

theorem su_spin (A : Mat 8) (hA : InSU4 A) : InSpin7 A := by
  refine ⟨hA.1.1, ?_⟩
  intro i
  fin_cases i
  · change matTrace (matMul (cliffG 0) A) = 0
    rw [trg_0]
    simp only [skew_get hA.1.1 1 4, skew_get hA.1.1 0 5, skew_get hA.1.1 3 6, skew_get hA.1.1 2 7]
    have h0 := congrFun (congrFun hA.1.2 (0 : Fin 8)) (4 : Fin 8)
    change matBracket A (cliffG 6) 0 4 = 0 at h0
    rw [brj_0_4] at h0
    have h1 := congrFun (congrFun hA.1.2 (1 : Fin 8)) (5 : Fin 8)
    change matBracket A (cliffG 6) 1 5 = 0 at h1
    rw [brj_1_5] at h1
    have h2 := congrFun (congrFun hA.1.2 (2 : Fin 8)) (6 : Fin 8)
    change matBracket A (cliffG 6) 2 6 = 0 at h2
    rw [brj_2_6] at h2
    have h3 := congrFun (congrFun hA.1.2 (3 : Fin 8)) (7 : Fin 8)
    change matBracket A (cliffG 6) 3 7 = 0 at h3
    rw [brj_3_7] at h3
    omega
  · change matTrace (matMul (cliffG 1) A) = 0
    rw [trg_1]
    simp only [skew_get hA.1.1 3 4, skew_get hA.1.1 2 5, skew_get hA.1.1 1 6, skew_get hA.1.1 0 7]
    have h0 := congrFun (congrFun hA.1.2 (0 : Fin 8)) (6 : Fin 8)
    change matBracket A (cliffG 6) 0 6 = 0 at h0
    rw [brj_0_6] at h0
    have h1 := congrFun (congrFun hA.1.2 (1 : Fin 8)) (7 : Fin 8)
    change matBracket A (cliffG 6) 1 7 = 0 at h1
    rw [brj_1_7] at h1
    have h2 := congrFun (congrFun hA.1.2 (2 : Fin 8)) (4 : Fin 8)
    change matBracket A (cliffG 6) 2 4 = 0 at h2
    rw [brj_2_4] at h2
    have h3 := congrFun (congrFun hA.1.2 (3 : Fin 8)) (5 : Fin 8)
    change matBracket A (cliffG 6) 3 5 = 0 at h3
    rw [brj_3_5] at h3
    omega
  · change matTrace (matMul (cliffG 2) A) = 0
    rw [trg_2]
    simp only [skew_get hA.1.1 1 2, skew_get hA.1.1 0 3, skew_get hA.1.1 5 6, skew_get hA.1.1 4 7]
    have h0 := congrFun (congrFun hA.1.2 (0 : Fin 8)) (2 : Fin 8)
    change matBracket A (cliffG 6) 0 2 = 0 at h0
    rw [brj_0_2] at h0
    have h1 := congrFun (congrFun hA.1.2 (1 : Fin 8)) (3 : Fin 8)
    change matBracket A (cliffG 6) 1 3 = 0 at h1
    rw [brj_1_3] at h1
    have h2 := congrFun (congrFun hA.1.2 (4 : Fin 8)) (6 : Fin 8)
    change matBracket A (cliffG 6) 4 6 = 0 at h2
    rw [brj_4_6] at h2
    have h3 := congrFun (congrFun hA.1.2 (5 : Fin 8)) (7 : Fin 8)
    change matBracket A (cliffG 6) 5 7 = 0 at h3
    rw [brj_5_7] at h3
    omega
  · change matTrace (matMul (cliffG 3) A) = 0
    rw [trg_3]
    simp only [skew_get hA.1.1 0 2, skew_get hA.1.1 1 3, skew_get hA.1.1 4 6, skew_get hA.1.1 5 7]
    have h0 := congrFun (congrFun hA.1.2 (0 : Fin 8)) (3 : Fin 8)
    change matBracket A (cliffG 6) 0 3 = 0 at h0
    rw [brj_0_3] at h0
    have h1 := congrFun (congrFun hA.1.2 (1 : Fin 8)) (2 : Fin 8)
    change matBracket A (cliffG 6) 1 2 = 0 at h1
    rw [brj_1_2] at h1
    have h2 := congrFun (congrFun hA.1.2 (4 : Fin 8)) (7 : Fin 8)
    change matBracket A (cliffG 6) 4 7 = 0 at h2
    rw [brj_4_7] at h2
    have h3 := congrFun (congrFun hA.1.2 (5 : Fin 8)) (6 : Fin 8)
    change matBracket A (cliffG 6) 5 6 = 0 at h3
    rw [brj_5_6] at h3
    omega
  · change matTrace (matMul (cliffG 4) A) = 0
    rw [trg_4]
    simp only [skew_get hA.1.1 2 4, skew_get hA.1.1 3 5, skew_get hA.1.1 0 6, skew_get hA.1.1 1 7]
    have h0 := congrFun (congrFun hA.1.2 (0 : Fin 8)) (7 : Fin 8)
    change matBracket A (cliffG 6) 0 7 = 0 at h0
    rw [brj_0_7] at h0
    have h1 := congrFun (congrFun hA.1.2 (1 : Fin 8)) (6 : Fin 8)
    change matBracket A (cliffG 6) 1 6 = 0 at h1
    rw [brj_1_6] at h1
    have h2 := congrFun (congrFun hA.1.2 (2 : Fin 8)) (5 : Fin 8)
    change matBracket A (cliffG 6) 2 5 = 0 at h2
    rw [brj_2_5] at h2
    have h3 := congrFun (congrFun hA.1.2 (3 : Fin 8)) (4 : Fin 8)
    change matBracket A (cliffG 6) 3 4 = 0 at h3
    rw [brj_3_4] at h3
    omega
  · change matTrace (matMul (cliffG 5) A) = 0
    rw [trg_5]
    simp only [skew_get hA.1.1 0 4, skew_get hA.1.1 1 5, skew_get hA.1.1 2 6, skew_get hA.1.1 3 7]
    have h0 := congrFun (congrFun hA.1.2 (0 : Fin 8)) (5 : Fin 8)
    change matBracket A (cliffG 6) 0 5 = 0 at h0
    rw [brj_0_5] at h0
    have h1 := congrFun (congrFun hA.1.2 (1 : Fin 8)) (4 : Fin 8)
    change matBracket A (cliffG 6) 1 4 = 0 at h1
    rw [brj_1_4] at h1
    have h2 := congrFun (congrFun hA.1.2 (2 : Fin 8)) (7 : Fin 8)
    change matBracket A (cliffG 6) 2 7 = 0 at h2
    rw [brj_2_7] at h2
    have h3 := congrFun (congrFun hA.1.2 (3 : Fin 8)) (6 : Fin 8)
    change matBracket A (cliffG 6) 3 6 = 0 at h3
    rw [brj_3_6] at h3
    omega
  · exact hA.2

theorem emb_su (X : Mat 7) (hX : IsSkew X) : InSU4 (spinEmb X) ↔ InSO6 X := by
  constructor
  · intro h
    refine ⟨hX, ?_⟩
    have h0 := congrFun (congrFun h.1.2 (0 : Fin 8)) (2 : Fin 8)
    change matBracket (spinEmb X) (cliffG 6) 0 2 = 0 at h0
    simp only [brj_0_2, emb_0_3, emb_1_2] at h0
    have h1 := congrFun (congrFun h.1.2 (0 : Fin 8)) (3 : Fin 8)
    change matBracket (spinEmb X) (cliffG 6) 0 3 = 0 at h1
    simp only [brj_0_3, emb_0_2, emb_1_3] at h1
    have h2 := congrFun (congrFun h.1.2 (0 : Fin 8)) (4 : Fin 8)
    change matBracket (spinEmb X) (cliffG 6) 0 4 = 0 at h2
    simp only [brj_0_4, emb_0_5, emb_1_4] at h2
    have h3 := congrFun (congrFun h.1.2 (0 : Fin 8)) (5 : Fin 8)
    change matBracket (spinEmb X) (cliffG 6) 0 5 = 0 at h3
    simp only [brj_0_5, emb_0_4, emb_1_5] at h3
    have h4 := congrFun (congrFun h.1.2 (0 : Fin 8)) (6 : Fin 8)
    change matBracket (spinEmb X) (cliffG 6) 0 6 = 0 at h4
    simp only [brj_0_6, emb_0_7, emb_1_6] at h4
    have h5 := congrFun (congrFun h.1.2 (0 : Fin 8)) (7 : Fin 8)
    change matBracket (spinEmb X) (cliffG 6) 0 7 = 0 at h5
    simp only [brj_0_7, emb_0_6, emb_1_7] at h5
    intro i
    fin_cases i
    · change X 0 6 = 0
      omega
    · change X 1 6 = 0
      omega
    · change X 2 6 = 0
      omega
    · change X 3 6 = 0
      omega
    · change X 4 6 = 0
      omega
    · change X 5 6 = 0
      omega
    · exact skew_diag hX 6
  · intro h
    refine ⟨⟨emb_skew X, ?_⟩, (emb_spin X).2 6⟩
    apply eq_of_upper (skew_bracket (emb_skew X) gskew_6) skew_zero
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
      · change matBracket (spinEmb X) (cliffG 6) 0 1 = 0
        simp only [brj_0_1, emb_0_0, emb_1_1]
        omega
      · change matBracket (spinEmb X) (cliffG 6) 0 2 = 0
        simp only [brj_0_2, emb_0_3, emb_1_2]
        have hz3 := h.2 (3 : Fin 7)
        change X 3 6 = 0 at hz3
        omega
      · change matBracket (spinEmb X) (cliffG 6) 0 3 = 0
        simp only [brj_0_3, emb_0_2, emb_1_3]
        have hz2 := h.2 (2 : Fin 7)
        change X 2 6 = 0 at hz2
        omega
      · change matBracket (spinEmb X) (cliffG 6) 0 4 = 0
        simp only [brj_0_4, emb_0_5, emb_1_4]
        have hz5 := h.2 (5 : Fin 7)
        change X 5 6 = 0 at hz5
        omega
      · change matBracket (spinEmb X) (cliffG 6) 0 5 = 0
        simp only [brj_0_5, emb_0_4, emb_1_5]
        have hz0 := h.2 (0 : Fin 7)
        change X 0 6 = 0 at hz0
        omega
      · change matBracket (spinEmb X) (cliffG 6) 0 6 = 0
        simp only [brj_0_6, emb_0_7, emb_1_6]
        have hz4 := h.2 (4 : Fin 7)
        change X 4 6 = 0 at hz4
        omega
      · change matBracket (spinEmb X) (cliffG 6) 0 7 = 0
        simp only [brj_0_7, emb_0_6, emb_1_7]
        have hz1 := h.2 (1 : Fin 7)
        change X 1 6 = 0 at hz1
        omega
    · fin_cases j
      · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
      · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
      · change matBracket (spinEmb X) (cliffG 6) 1 2 = 0
        simp only [brj_1_2, emb_1_3, emb_0_2]
        have hz2 := h.2 (2 : Fin 7)
        change X 2 6 = 0 at hz2
        omega
      · change matBracket (spinEmb X) (cliffG 6) 1 3 = 0
        simp only [brj_1_3, emb_1_2, emb_0_3]
        have hz3 := h.2 (3 : Fin 7)
        change X 3 6 = 0 at hz3
        omega
      · change matBracket (spinEmb X) (cliffG 6) 1 4 = 0
        simp only [brj_1_4, emb_1_5, emb_0_4]
        have hz0 := h.2 (0 : Fin 7)
        change X 0 6 = 0 at hz0
        omega
      · change matBracket (spinEmb X) (cliffG 6) 1 5 = 0
        simp only [brj_1_5, emb_1_4, emb_0_5]
        have hz5 := h.2 (5 : Fin 7)
        change X 5 6 = 0 at hz5
        omega
      · change matBracket (spinEmb X) (cliffG 6) 1 6 = 0
        simp only [brj_1_6, emb_1_7, emb_0_6]
        have hz1 := h.2 (1 : Fin 7)
        change X 1 6 = 0 at hz1
        omega
      · change matBracket (spinEmb X) (cliffG 6) 1 7 = 0
        simp only [brj_1_7, emb_1_6, emb_0_7]
        have hz4 := h.2 (4 : Fin 7)
        change X 4 6 = 0 at hz4
        omega
    · fin_cases j
      · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
      · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
      · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
      · change matBracket (spinEmb X) (cliffG 6) 2 3 = 0
        simp only [brj_2_3, emb_2_2, emb_3_3]
        omega
      · change matBracket (spinEmb X) (cliffG 6) 2 4 = 0
        simp only [brj_2_4, emb_2_5, emb_3_4]
        have hz4 := h.2 (4 : Fin 7)
        change X 4 6 = 0 at hz4
        omega
      · change matBracket (spinEmb X) (cliffG 6) 2 5 = 0
        simp only [brj_2_5, emb_2_4, emb_3_5]
        have hz1 := h.2 (1 : Fin 7)
        change X 1 6 = 0 at hz1
        omega
      · change matBracket (spinEmb X) (cliffG 6) 2 6 = 0
        simp only [brj_2_6, emb_2_7, emb_3_6]
        have hz5 := h.2 (5 : Fin 7)
        change X 5 6 = 0 at hz5
        omega
      · change matBracket (spinEmb X) (cliffG 6) 2 7 = 0
        simp only [brj_2_7, emb_2_6, emb_3_7]
        have hz0 := h.2 (0 : Fin 7)
        change X 0 6 = 0 at hz0
        omega
    · fin_cases j
      · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
      · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
      · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
      · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
      · change matBracket (spinEmb X) (cliffG 6) 3 4 = 0
        simp only [brj_3_4, emb_3_5, emb_2_4]
        have hz1 := h.2 (1 : Fin 7)
        change X 1 6 = 0 at hz1
        omega
      · change matBracket (spinEmb X) (cliffG 6) 3 5 = 0
        simp only [brj_3_5, emb_3_4, emb_2_5]
        have hz4 := h.2 (4 : Fin 7)
        change X 4 6 = 0 at hz4
        omega
      · change matBracket (spinEmb X) (cliffG 6) 3 6 = 0
        simp only [brj_3_6, emb_3_7, emb_2_6]
        have hz0 := h.2 (0 : Fin 7)
        change X 0 6 = 0 at hz0
        omega
      · change matBracket (spinEmb X) (cliffG 6) 3 7 = 0
        simp only [brj_3_7, emb_3_6, emb_2_7]
        have hz5 := h.2 (5 : Fin 7)
        change X 5 6 = 0 at hz5
        omega
    · fin_cases j
      · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
      · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
      · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
      · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
      · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
      · change matBracket (spinEmb X) (cliffG 6) 4 5 = 0
        simp only [brj_4_5, emb_4_4, emb_5_5]
        omega
      · change matBracket (spinEmb X) (cliffG 6) 4 6 = 0
        simp only [brj_4_6, emb_4_7, emb_5_6]
        have hz3 := h.2 (3 : Fin 7)
        change X 3 6 = 0 at hz3
        omega
      · change matBracket (spinEmb X) (cliffG 6) 4 7 = 0
        simp only [brj_4_7, emb_4_6, emb_5_7]
        have hz2 := h.2 (2 : Fin 7)
        change X 2 6 = 0 at hz2
        omega
    · fin_cases j
      · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
      · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
      · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
      · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
      · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
      · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
      · change matBracket (spinEmb X) (cliffG 6) 5 6 = 0
        simp only [brj_5_6, emb_5_7, emb_4_6]
        have hz2 := h.2 (2 : Fin 7)
        change X 2 6 = 0 at hz2
        omega
      · change matBracket (spinEmb X) (cliffG 6) 5 7 = 0
        simp only [brj_5_7, emb_5_6, emb_4_7]
        have hz3 := h.2 (3 : Fin 7)
        change X 3 6 = 0 at hz3
        omega
    · fin_cases j
      · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
      · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
      · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
      · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
      · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
      · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
      · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
      · change matBracket (spinEmb X) (cliffG 6) 6 7 = 0
        simp only [brj_6_7, emb_6_6, emb_7_7]
        omega
    · fin_cases j
      · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
      · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
      · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
      · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
      · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
      · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
      · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
      · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim

theorem so6_bracket {X Y : Mat 7} (hX : InSO6 X) (hY : InSO6 Y) :
    InSO6 (matBracket X Y) := by
  refine ⟨skew_bracket hX.1 hY.1, ?_⟩
  intro a
  change matBracket X Y a 6 = 0
  have hx : ∀ k : Fin 7, X k 6 = 0 := hX.2
  have hy : ∀ k : Fin 7, Y k 6 = 0 := hY.2
  simp [br7, hx, hy]

theorem su_bracket (A B : Mat 8) (hA : InSU4 A) (hB : InSU4 B) :
    InSU4 (matBracket A B) := by
  have hsA := su_spin A hA
  have hsB := su_spin B hB
  have ha := (spin_iff_decomp A hsA.1).1 hsA
  have hb := (spin_iff_decomp B hsB.1).1 hsB
  have hpa : InSO6 (spinProj A) := by
    apply (emb_su _ (proj_skew A)).1
    rw [← ha]
    exact (su_scale_iff (by decide : (8 : Int) ≠ 0) A).2 hA
  have hpb : InSO6 (spinProj B) := by
    apply (emb_su _ (proj_skew B)).1
    rw [← hb]
    exact (su_scale_iff (by decide : (8 : Int) ≠ 0) B).2 hB
  have hbr := so6_bracket hpa hpb
  have hh : matBracket (matScale 8 A) (matScale 8 B) = matScale 64 (matBracket A B) := by
    rw [bracket_scale_left, bracket_scale_right, scale_scale]
    rfl
  rw [ha, hb, emb_bracket _ _ (proj_skew A) (proj_skew B)] at hh
  apply (su_scale_iff (by decide : (64 : Int) ≠ 0) _).1
  rw [← hh]
  apply (su_scale_iff (by decide : (2 : Int) ≠ 0) _).2
  exact (emb_su _ hbr.1).2 hbr

theorem cartbr7_0_1 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 0 1 = 0 := by
  simp only [br7, c7_0_0, c7_0_1, c7_0_2, c7_0_3, c7_0_4, c7_0_5, c7_0_6, c7_1_1, c7_2_1, c7_3_1, c7_4_1, c7_5_1, c7_6_1]; ring

theorem cartbr7_0_2 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 0 2 = 0 := by
  simp only [br7, c7_0_0, c7_0_1, c7_0_2, c7_0_3, c7_0_4, c7_0_5, c7_0_6, c7_1_2, c7_2_2, c7_3_2, c7_4_2, c7_5_2, c7_6_2]; ring

theorem cartbr7_0_3 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 0 3 = 0 := by
  simp only [br7, c7_0_0, c7_0_1, c7_0_2, c7_0_3, c7_0_4, c7_0_5, c7_0_6, c7_1_3, c7_2_3, c7_3_3, c7_4_3, c7_5_3, c7_6_3]; ring

theorem cartbr7_0_4 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 0 4 = 0 := by
  simp only [br7, c7_0_0, c7_0_1, c7_0_2, c7_0_3, c7_0_4, c7_0_5, c7_0_6, c7_1_4, c7_2_4, c7_3_4, c7_4_4, c7_5_4, c7_6_4]; ring

theorem cartbr7_0_5 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 0 5 = 0 := by
  simp only [br7, c7_0_0, c7_0_1, c7_0_2, c7_0_3, c7_0_4, c7_0_5, c7_0_6, c7_1_5, c7_2_5, c7_3_5, c7_4_5, c7_5_5, c7_6_5]; ring

theorem cartbr7_0_6 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 0 6 = 0 := by
  simp only [br7, c7_0_0, c7_0_1, c7_0_2, c7_0_3, c7_0_4, c7_0_5, c7_0_6, c7_1_6, c7_2_6, c7_3_6, c7_4_6, c7_5_6, c7_6_6]; ring

theorem cartbr7_1_2 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 1 2 = 0 := by
  simp only [br7, c7_1_0, c7_1_1, c7_1_2, c7_1_3, c7_1_4, c7_1_5, c7_1_6, c7_0_2, c7_2_2, c7_3_2, c7_4_2, c7_5_2, c7_6_2]; ring

theorem cartbr7_1_3 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 1 3 = 0 := by
  simp only [br7, c7_1_0, c7_1_1, c7_1_2, c7_1_3, c7_1_4, c7_1_5, c7_1_6, c7_0_3, c7_2_3, c7_3_3, c7_4_3, c7_5_3, c7_6_3]; ring

theorem cartbr7_1_4 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 1 4 = 0 := by
  simp only [br7, c7_1_0, c7_1_1, c7_1_2, c7_1_3, c7_1_4, c7_1_5, c7_1_6, c7_0_4, c7_2_4, c7_3_4, c7_4_4, c7_5_4, c7_6_4]; ring

theorem cartbr7_1_5 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 1 5 = 0 := by
  simp only [br7, c7_1_0, c7_1_1, c7_1_2, c7_1_3, c7_1_4, c7_1_5, c7_1_6, c7_0_5, c7_2_5, c7_3_5, c7_4_5, c7_5_5, c7_6_5]; ring

theorem cartbr7_1_6 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 1 6 = 0 := by
  simp only [br7, c7_1_0, c7_1_1, c7_1_2, c7_1_3, c7_1_4, c7_1_5, c7_1_6, c7_0_6, c7_2_6, c7_3_6, c7_4_6, c7_5_6, c7_6_6]; ring

theorem cartbr7_2_3 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 2 3 = 0 := by
  simp only [br7, c7_2_0, c7_2_1, c7_2_2, c7_2_3, c7_2_4, c7_2_5, c7_2_6, c7_0_3, c7_1_3, c7_3_3, c7_4_3, c7_5_3, c7_6_3]; ring

theorem cartbr7_2_4 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 2 4 = 0 := by
  simp only [br7, c7_2_0, c7_2_1, c7_2_2, c7_2_3, c7_2_4, c7_2_5, c7_2_6, c7_0_4, c7_1_4, c7_3_4, c7_4_4, c7_5_4, c7_6_4]; ring

theorem cartbr7_2_5 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 2 5 = 0 := by
  simp only [br7, c7_2_0, c7_2_1, c7_2_2, c7_2_3, c7_2_4, c7_2_5, c7_2_6, c7_0_5, c7_1_5, c7_3_5, c7_4_5, c7_5_5, c7_6_5]; ring

theorem cartbr7_2_6 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 2 6 = 0 := by
  simp only [br7, c7_2_0, c7_2_1, c7_2_2, c7_2_3, c7_2_4, c7_2_5, c7_2_6, c7_0_6, c7_1_6, c7_3_6, c7_4_6, c7_5_6, c7_6_6]; ring

theorem cartbr7_3_4 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 3 4 = 0 := by
  simp only [br7, c7_3_0, c7_3_1, c7_3_2, c7_3_3, c7_3_4, c7_3_5, c7_3_6, c7_0_4, c7_1_4, c7_2_4, c7_4_4, c7_5_4, c7_6_4]; ring

theorem cartbr7_3_5 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 3 5 = 0 := by
  simp only [br7, c7_3_0, c7_3_1, c7_3_2, c7_3_3, c7_3_4, c7_3_5, c7_3_6, c7_0_5, c7_1_5, c7_2_5, c7_4_5, c7_5_5, c7_6_5]; ring

theorem cartbr7_3_6 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 3 6 = 0 := by
  simp only [br7, c7_3_0, c7_3_1, c7_3_2, c7_3_3, c7_3_4, c7_3_5, c7_3_6, c7_0_6, c7_1_6, c7_2_6, c7_4_6, c7_5_6, c7_6_6]; ring

theorem cartbr7_4_5 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 4 5 = 0 := by
  simp only [br7, c7_4_0, c7_4_1, c7_4_2, c7_4_3, c7_4_4, c7_4_5, c7_4_6, c7_0_5, c7_1_5, c7_2_5, c7_3_5, c7_5_5, c7_6_5]; ring

theorem cartbr7_4_6 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 4 6 = 0 := by
  simp only [br7, c7_4_0, c7_4_1, c7_4_2, c7_4_3, c7_4_4, c7_4_5, c7_4_6, c7_0_6, c7_1_6, c7_2_6, c7_3_6, c7_5_6, c7_6_6]; ring

theorem cartbr7_5_6 (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) 5 6 = 0 := by
  simp only [br7, c7_5_0, c7_5_1, c7_5_2, c7_5_3, c7_5_4, c7_5_5, c7_5_6, c7_0_6, c7_1_6, c7_2_6, c7_3_6, c7_4_6, c7_6_6]; ring

theorem cart7_bracket (t s : Fin 3 → Int) : matBracket (cartanSO7 t) (cartanSO7 s) = matZero := by
  apply eq_of_upper (skew_bracket (cart7_skew t) (cart7_skew s)) skew_zero
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 7) < 0)) hij).elim
    · exact cartbr7_0_1 t s
    · exact cartbr7_0_2 t s
    · exact cartbr7_0_3 t s
    · exact cartbr7_0_4 t s
    · exact cartbr7_0_5 t s
    · exact cartbr7_0_6 t s
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 7) < 1)) hij).elim
    · exact cartbr7_1_2 t s
    · exact cartbr7_1_3 t s
    · exact cartbr7_1_4 t s
    · exact cartbr7_1_5 t s
    · exact cartbr7_1_6 t s
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 7) < 2)) hij).elim
    · exact cartbr7_2_3 t s
    · exact cartbr7_2_4 t s
    · exact cartbr7_2_5 t s
    · exact cartbr7_2_6 t s
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 7) < 3)) hij).elim
    · exact cartbr7_3_4 t s
    · exact cartbr7_3_5 t s
    · exact cartbr7_3_6 t s
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 7) < 4)) hij).elim
    · exact cartbr7_4_5 t s
    · exact cartbr7_4_6 t s
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 7) < 5)) hij).elim
    · exact cartbr7_5_6 t s
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 7) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 7) < 6)) hij).elim

theorem cartbr8_0_1 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 0 1 = 0 := by
  simp only [br8, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7, c8_1_1, c8_2_1, c8_3_1, c8_4_1, c8_5_1, c8_6_1, c8_7_1]; ring

theorem cartbr8_0_2 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 0 2 = 0 := by
  simp only [br8, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7, c8_1_2, c8_2_2, c8_3_2, c8_4_2, c8_5_2, c8_6_2, c8_7_2]; ring

theorem cartbr8_0_3 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 0 3 = 0 := by
  simp only [br8, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7, c8_1_3, c8_2_3, c8_3_3, c8_4_3, c8_5_3, c8_6_3, c8_7_3]; ring

theorem cartbr8_0_4 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 0 4 = 0 := by
  simp only [br8, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7, c8_1_4, c8_2_4, c8_3_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4]; ring

theorem cartbr8_0_5 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 0 5 = 0 := by
  simp only [br8, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7, c8_1_5, c8_2_5, c8_3_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5]; ring

theorem cartbr8_0_6 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 0 6 = 0 := by
  simp only [br8, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6]; ring

theorem cartbr8_0_7 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 0 7 = 0 := by
  simp only [br8, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7]; ring

theorem cartbr8_1_2 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 1 2 = 0 := by
  simp only [br8, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_6, c8_1_7, c8_0_2, c8_2_2, c8_3_2, c8_4_2, c8_5_2, c8_6_2, c8_7_2]; ring

theorem cartbr8_1_3 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 1 3 = 0 := by
  simp only [br8, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_6, c8_1_7, c8_0_3, c8_2_3, c8_3_3, c8_4_3, c8_5_3, c8_6_3, c8_7_3]; ring

theorem cartbr8_1_4 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 1 4 = 0 := by
  simp only [br8, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_6, c8_1_7, c8_0_4, c8_2_4, c8_3_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4]; ring

theorem cartbr8_1_5 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 1 5 = 0 := by
  simp only [br8, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_6, c8_1_7, c8_0_5, c8_2_5, c8_3_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5]; ring

theorem cartbr8_1_6 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 1 6 = 0 := by
  simp only [br8, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_6, c8_1_7, c8_0_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6]; ring

theorem cartbr8_1_7 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 1 7 = 0 := by
  simp only [br8, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_6, c8_1_7, c8_0_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7]; ring

theorem cartbr8_2_3 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 2 3 = 0 := by
  simp only [br8, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_5, c8_2_6, c8_2_7, c8_0_3, c8_1_3, c8_3_3, c8_4_3, c8_5_3, c8_6_3, c8_7_3]; ring

theorem cartbr8_2_4 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 2 4 = 0 := by
  simp only [br8, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_5, c8_2_6, c8_2_7, c8_0_4, c8_1_4, c8_3_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4]; ring

theorem cartbr8_2_5 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 2 5 = 0 := by
  simp only [br8, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_5, c8_2_6, c8_2_7, c8_0_5, c8_1_5, c8_3_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5]; ring

theorem cartbr8_2_6 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 2 6 = 0 := by
  simp only [br8, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_5, c8_2_6, c8_2_7, c8_0_6, c8_1_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6]; ring

theorem cartbr8_2_7 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 2 7 = 0 := by
  simp only [br8, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_5, c8_2_6, c8_2_7, c8_0_7, c8_1_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7]; ring

theorem cartbr8_3_4 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 3 4 = 0 := by
  simp only [br8, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_4, c8_3_5, c8_3_6, c8_3_7, c8_0_4, c8_1_4, c8_2_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4]; ring

theorem cartbr8_3_5 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 3 5 = 0 := by
  simp only [br8, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_4, c8_3_5, c8_3_6, c8_3_7, c8_0_5, c8_1_5, c8_2_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5]; ring

theorem cartbr8_3_6 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 3 6 = 0 := by
  simp only [br8, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_4, c8_3_5, c8_3_6, c8_3_7, c8_0_6, c8_1_6, c8_2_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6]; ring

theorem cartbr8_3_7 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 3 7 = 0 := by
  simp only [br8, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_4, c8_3_5, c8_3_6, c8_3_7, c8_0_7, c8_1_7, c8_2_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7]; ring

theorem cartbr8_4_5 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 4 5 = 0 := by
  simp only [br8, c8_4_0, c8_4_1, c8_4_2, c8_4_3, c8_4_4, c8_4_5, c8_4_6, c8_4_7, c8_0_5, c8_1_5, c8_2_5, c8_3_5, c8_5_5, c8_6_5, c8_7_5]; ring

theorem cartbr8_4_6 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 4 6 = 0 := by
  simp only [br8, c8_4_0, c8_4_1, c8_4_2, c8_4_3, c8_4_4, c8_4_5, c8_4_6, c8_4_7, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_5_6, c8_6_6, c8_7_6]; ring

theorem cartbr8_4_7 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 4 7 = 0 := by
  simp only [br8, c8_4_0, c8_4_1, c8_4_2, c8_4_3, c8_4_4, c8_4_5, c8_4_6, c8_4_7, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_5_7, c8_6_7, c8_7_7]; ring

theorem cartbr8_5_6 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 5 6 = 0 := by
  simp only [br8, c8_5_0, c8_5_1, c8_5_2, c8_5_3, c8_5_4, c8_5_5, c8_5_6, c8_5_7, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_6_6, c8_7_6]; ring

theorem cartbr8_5_7 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 5 7 = 0 := by
  simp only [br8, c8_5_0, c8_5_1, c8_5_2, c8_5_3, c8_5_4, c8_5_5, c8_5_6, c8_5_7, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_6_7, c8_7_7]; ring

theorem cartbr8_6_7 (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) 6 7 = 0 := by
  simp only [br8, c8_6_0, c8_6_1, c8_6_2, c8_6_3, c8_6_4, c8_6_5, c8_6_6, c8_6_7, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_7_7]; ring

theorem cart8_bracket (lam mu : Fin 4 → Int) : matBracket (cartanSO8 lam) (cartanSO8 mu) = matZero := by
  apply eq_of_upper (skew_bracket (cart8_skew lam) (cart8_skew mu)) skew_zero
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
    · exact cartbr8_0_1 lam mu
    · exact cartbr8_0_2 lam mu
    · exact cartbr8_0_3 lam mu
    · exact cartbr8_0_4 lam mu
    · exact cartbr8_0_5 lam mu
    · exact cartbr8_0_6 lam mu
    · exact cartbr8_0_7 lam mu
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
    · exact cartbr8_1_2 lam mu
    · exact cartbr8_1_3 lam mu
    · exact cartbr8_1_4 lam mu
    · exact cartbr8_1_5 lam mu
    · exact cartbr8_1_6 lam mu
    · exact cartbr8_1_7 lam mu
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
    · exact cartbr8_2_3 lam mu
    · exact cartbr8_2_4 lam mu
    · exact cartbr8_2_5 lam mu
    · exact cartbr8_2_6 lam mu
    · exact cartbr8_2_7 lam mu
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
    · exact cartbr8_3_4 lam mu
    · exact cartbr8_3_5 lam mu
    · exact cartbr8_3_6 lam mu
    · exact cartbr8_3_7 lam mu
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
    · exact cartbr8_4_5 lam mu
    · exact cartbr8_4_6 lam mu
    · exact cartbr8_4_7 lam mu
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
    · exact cartbr8_5_6 lam mu
    · exact cartbr8_5_7 lam mu
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
    · exact cartbr8_6_7 lam mu
  · fin_cases j
    · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim

theorem cart8_u (lam : Fin 4 → Int) : InU4 (cartanSO8 lam) := by
  refine ⟨cart8_skew lam, ?_⟩
  apply eq_of_upper (skew_bracket (cart8_skew lam) gskew_6) skew_zero
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
    · change matBracket (cartanSO8 lam) (cliffG 6) 0 1 = 0
      simp only [brj_0_1, c8_0_0, c8_1_1]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 0 2 = 0
      simp only [brj_0_2, c8_0_3, c8_1_2]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 0 3 = 0
      simp only [brj_0_3, c8_0_2, c8_1_3]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 0 4 = 0
      simp only [brj_0_4, c8_0_5, c8_1_4]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 0 5 = 0
      simp only [brj_0_5, c8_0_4, c8_1_5]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 0 6 = 0
      simp only [brj_0_6, c8_0_7, c8_1_6]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 0 7 = 0
      simp only [brj_0_7, c8_0_6, c8_1_7]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
    · change matBracket (cartanSO8 lam) (cliffG 6) 1 2 = 0
      simp only [brj_1_2, c8_1_3, c8_0_2]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 1 3 = 0
      simp only [brj_1_3, c8_1_2, c8_0_3]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 1 4 = 0
      simp only [brj_1_4, c8_1_5, c8_0_4]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 1 5 = 0
      simp only [brj_1_5, c8_1_4, c8_0_5]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 1 6 = 0
      simp only [brj_1_6, c8_1_7, c8_0_6]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 1 7 = 0
      simp only [brj_1_7, c8_1_6, c8_0_7]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
    · change matBracket (cartanSO8 lam) (cliffG 6) 2 3 = 0
      simp only [brj_2_3, c8_2_2, c8_3_3]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 2 4 = 0
      simp only [brj_2_4, c8_2_5, c8_3_4]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 2 5 = 0
      simp only [brj_2_5, c8_2_4, c8_3_5]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 2 6 = 0
      simp only [brj_2_6, c8_2_7, c8_3_6]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 2 7 = 0
      simp only [brj_2_7, c8_2_6, c8_3_7]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
    · change matBracket (cartanSO8 lam) (cliffG 6) 3 4 = 0
      simp only [brj_3_4, c8_3_5, c8_2_4]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 3 5 = 0
      simp only [brj_3_5, c8_3_4, c8_2_5]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 3 6 = 0
      simp only [brj_3_6, c8_3_7, c8_2_6]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 3 7 = 0
      simp only [brj_3_7, c8_3_6, c8_2_7]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
    · change matBracket (cartanSO8 lam) (cliffG 6) 4 5 = 0
      simp only [brj_4_5, c8_4_4, c8_5_5]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 4 6 = 0
      simp only [brj_4_6, c8_4_7, c8_5_6]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 4 7 = 0
      simp only [brj_4_7, c8_4_6, c8_5_7]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
    · change matBracket (cartanSO8 lam) (cliffG 6) 5 6 = 0
      simp only [brj_5_6, c8_5_7, c8_4_6]; ring
    · change matBracket (cartanSO8 lam) (cliffG 6) 5 7 = 0
      simp only [brj_5_7, c8_5_6, c8_4_7]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
    · change matBracket (cartanSO8 lam) (cliffG 6) 6 7 = 0
      simp only [brj_6_7, c8_6_6, c8_7_7]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim

theorem carttr_0 (lam : Fin 4 → Int) : matTrace (matMul (cliffG 0) (cartanSO8 lam)) = 0 := by
  simp only [trg_0, c8_5_0, c8_4_1, c8_7_2, c8_6_3, c8_1_4, c8_0_5, c8_3_6, c8_2_7]; ring

theorem carttr_1 (lam : Fin 4 → Int) : matTrace (matMul (cliffG 1) (cartanSO8 lam)) = 0 := by
  simp only [trg_1, c8_7_0, c8_6_1, c8_5_2, c8_4_3, c8_3_4, c8_2_5, c8_1_6, c8_0_7]; ring

theorem carttr_2 (lam : Fin 4 → Int) : matTrace (matMul (cliffG 2) (cartanSO8 lam)) = 0 := by
  simp only [trg_2, c8_3_0, c8_2_1, c8_1_2, c8_0_3, c8_7_4, c8_6_5, c8_5_6, c8_4_7]; ring

theorem carttr_3 (lam : Fin 4 → Int) : matTrace (matMul (cliffG 3) (cartanSO8 lam)) = 0 := by
  simp only [trg_3, c8_2_0, c8_3_1, c8_0_2, c8_1_3, c8_6_4, c8_7_5, c8_4_6, c8_5_7]; ring

theorem carttr_4 (lam : Fin 4 → Int) : matTrace (matMul (cliffG 4) (cartanSO8 lam)) = 0 := by
  simp only [trg_4, c8_6_0, c8_7_1, c8_4_2, c8_5_3, c8_2_4, c8_3_5, c8_0_6, c8_1_7]; ring

theorem carttr_5 (lam : Fin 4 → Int) : matTrace (matMul (cliffG 5) (cartanSO8 lam)) = 0 := by
  simp only [trg_5, c8_4_0, c8_5_1, c8_6_2, c8_7_3, c8_0_4, c8_1_5, c8_2_6, c8_3_7]; ring

theorem carttr_6 (lam : Fin 4 → Int) : matTrace (matMul (cliffG 6) (cartanSO8 lam)) = -2 * (lam 0 + lam 1 + lam 2 + lam 3) := by
  simp only [trg_6, c8_1_0, c8_0_1, c8_3_2, c8_2_3, c8_5_4, c8_4_5, c8_7_6, c8_6_7]; ring


theorem cart8_spin_sum (lam : Fin 4 → Int) :
    InSpin7 (cartanSO8 lam) ↔ lam 0 + lam 1 + lam 2 + lam 3 = 0 := by
  constructor
  · intro h
    have h6 := h.2 (6 : Fin 7)
    rw [carttr_6] at h6
    omega
  · intro h
    refine ⟨cart8_skew lam, ?_⟩
    intro i
    fin_cases i
    · exact carttr_0 lam
    · exact carttr_1 lam
    · exact carttr_2 lam
    · exact carttr_3 lam
    · exact carttr_4 lam
    · exact carttr_5 lam
    · change matTrace (matMul (cliffG 6) (cartanSO8 lam)) = 0
      rw [carttr_6, h, mul_zero]

theorem cart8_spin_su (lam : Fin 4 → Int) : InSpin7 (cartanSO8 lam) ↔ InSU4 (cartanSO8 lam) :=
  ⟨fun h => ⟨cart8_u lam, h.2 6⟩, su_spin _⟩

theorem w_0 (t : Fin 3 → Int) : cartanSpinWeights t 0 = t 0 + t 1 + t 2 := by
  rfl

theorem w_1 (t : Fin 3 → Int) : cartanSpinWeights t 1 = -t 0 - t 1 + t 2 := by
  rfl

theorem w_2 (t : Fin 3 → Int) : cartanSpinWeights t 2 = t 0 - t 1 - t 2 := by
  rfl

theorem w_3 (t : Fin 3 → Int) : cartanSpinWeights t 3 = -t 0 + t 1 - t 2 := by
  rfl

theorem iw_0 (lam : Fin 4 → Int) : cartanInvWeights lam 0 = lam 0 + lam 2 := by
  rfl

theorem iw_1 (lam : Fin 4 → Int) : cartanInvWeights lam 1 = lam 0 + lam 3 := by
  rfl

theorem iw_2 (lam : Fin 4 → Int) : cartanInvWeights lam 2 = lam 0 + lam 1 := by
  rfl

theorem cart_image (t : Fin 3 → Int) : spinEmb (cartanSO7 t) = cartanSO8 (cartanSpinWeights t) := by
  apply eq_of_upper (emb_skew _) (cart8_skew _)
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
    · change spinEmb (cartanSO7 t) 0 1 = cartanSO8 (cartanSpinWeights t) 0 1
      simp only [emb_0_1, c8_0_1, c7_0_5, c7_1_4, c7_2_3, w_0]; ring
    · change spinEmb (cartanSO7 t) 0 2 = cartanSO8 (cartanSpinWeights t) 0 2
      simp only [emb_0_2, c8_0_2, c7_0_1, c7_2_6, c7_4_5]; ring
    · change spinEmb (cartanSO7 t) 0 3 = cartanSO8 (cartanSpinWeights t) 0 3
      simp only [emb_0_3, c8_0_3, c7_0_4, c7_1_5, c7_3_6]; ring
    · change spinEmb (cartanSO7 t) 0 4 = cartanSO8 (cartanSpinWeights t) 0 4
      simp only [emb_0_4, c8_0_4, c7_0_6, c7_1_2, c7_3_4]; ring
    · change spinEmb (cartanSO7 t) 0 5 = cartanSO8 (cartanSpinWeights t) 0 5
      simp only [emb_0_5, c8_0_5, c7_1_3, c7_2_4, c7_5_6]; ring
    · change spinEmb (cartanSO7 t) 0 6 = cartanSO8 (cartanSpinWeights t) 0 6
      simp only [emb_0_6, c8_0_6, c7_0_2, c7_1_6, c7_3_5]; ring
    · change spinEmb (cartanSO7 t) 0 7 = cartanSO8 (cartanSpinWeights t) 0 7
      simp only [emb_0_7, c8_0_7, c7_0_3, c7_2_5, c7_4_6]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
    · change spinEmb (cartanSO7 t) 1 2 = cartanSO8 (cartanSpinWeights t) 1 2
      simp only [emb_1_2, c8_1_2, c7_0_4, c7_1_5, c7_3_6]; ring
    · change spinEmb (cartanSO7 t) 1 3 = cartanSO8 (cartanSpinWeights t) 1 3
      simp only [emb_1_3, c8_1_3, c7_0_1, c7_2_6, c7_4_5]; ring
    · change spinEmb (cartanSO7 t) 1 4 = cartanSO8 (cartanSpinWeights t) 1 4
      simp only [emb_1_4, c8_1_4, c7_1_3, c7_2_4, c7_5_6]; ring
    · change spinEmb (cartanSO7 t) 1 5 = cartanSO8 (cartanSpinWeights t) 1 5
      simp only [emb_1_5, c8_1_5, c7_0_6, c7_1_2, c7_3_4]; ring
    · change spinEmb (cartanSO7 t) 1 6 = cartanSO8 (cartanSpinWeights t) 1 6
      simp only [emb_1_6, c8_1_6, c7_0_3, c7_2_5, c7_4_6]; ring
    · change spinEmb (cartanSO7 t) 1 7 = cartanSO8 (cartanSpinWeights t) 1 7
      simp only [emb_1_7, c8_1_7, c7_0_2, c7_1_6, c7_3_5]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
    · change spinEmb (cartanSO7 t) 2 3 = cartanSO8 (cartanSpinWeights t) 2 3
      simp only [emb_2_3, c8_2_3, c7_0_5, c7_1_4, c7_2_3, w_1]; ring
    · change spinEmb (cartanSO7 t) 2 4 = cartanSO8 (cartanSpinWeights t) 2 4
      simp only [emb_2_4, c8_2_4, c7_0_2, c7_1_6, c7_3_5]; ring
    · change spinEmb (cartanSO7 t) 2 5 = cartanSO8 (cartanSpinWeights t) 2 5
      simp only [emb_2_5, c8_2_5, c7_0_3, c7_2_5, c7_4_6]; ring
    · change spinEmb (cartanSO7 t) 2 6 = cartanSO8 (cartanSpinWeights t) 2 6
      simp only [emb_2_6, c8_2_6, c7_0_6, c7_1_2, c7_3_4]; ring
    · change spinEmb (cartanSO7 t) 2 7 = cartanSO8 (cartanSpinWeights t) 2 7
      simp only [emb_2_7, c8_2_7, c7_1_3, c7_2_4, c7_5_6]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
    · change spinEmb (cartanSO7 t) 3 4 = cartanSO8 (cartanSpinWeights t) 3 4
      simp only [emb_3_4, c8_3_4, c7_0_3, c7_2_5, c7_4_6]; ring
    · change spinEmb (cartanSO7 t) 3 5 = cartanSO8 (cartanSpinWeights t) 3 5
      simp only [emb_3_5, c8_3_5, c7_0_2, c7_1_6, c7_3_5]; ring
    · change spinEmb (cartanSO7 t) 3 6 = cartanSO8 (cartanSpinWeights t) 3 6
      simp only [emb_3_6, c8_3_6, c7_1_3, c7_2_4, c7_5_6]; ring
    · change spinEmb (cartanSO7 t) 3 7 = cartanSO8 (cartanSpinWeights t) 3 7
      simp only [emb_3_7, c8_3_7, c7_0_6, c7_1_2, c7_3_4]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
    · change spinEmb (cartanSO7 t) 4 5 = cartanSO8 (cartanSpinWeights t) 4 5
      simp only [emb_4_5, c8_4_5, c7_0_5, c7_1_4, c7_2_3, w_2]; ring
    · change spinEmb (cartanSO7 t) 4 6 = cartanSO8 (cartanSpinWeights t) 4 6
      simp only [emb_4_6, c8_4_6, c7_0_1, c7_2_6, c7_4_5]; ring
    · change spinEmb (cartanSO7 t) 4 7 = cartanSO8 (cartanSpinWeights t) 4 7
      simp only [emb_4_7, c8_4_7, c7_0_4, c7_1_5, c7_3_6]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
    · change spinEmb (cartanSO7 t) 5 6 = cartanSO8 (cartanSpinWeights t) 5 6
      simp only [emb_5_6, c8_5_6, c7_0_4, c7_1_5, c7_3_6]; ring
    · change spinEmb (cartanSO7 t) 5 7 = cartanSO8 (cartanSpinWeights t) 5 7
      simp only [emb_5_7, c8_5_7, c7_0_1, c7_2_6, c7_4_5]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
    · change spinEmb (cartanSO7 t) 6 7 = cartanSO8 (cartanSpinWeights t) 6 7
      simp only [emb_6_7, c8_6_7, c7_0_5, c7_1_4, c7_2_3, w_3]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim

theorem cart_inv (lam : Fin 4 → Int) (h : lam 0 + lam 1 + lam 2 + lam 3 = 0) : spinEmb (cartanSO7 (cartanInvWeights lam)) = matScale 2 (cartanSO8 lam) := by
  rw [cart_image]
  apply eq_of_upper (cart8_skew _) ((skew_scale_iff (by decide : (2 : Int) ≠ 0) _).2 (cart8_skew lam))
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 0 1 = matScale 2 (cartanSO8 lam) 0 1
      simp only [matScale, c8_0_1, w_0, iw_0, iw_1, iw_2]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 0 2 = matScale 2 (cartanSO8 lam) 0 2
      simp only [matScale, c8_0_2]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 0 3 = matScale 2 (cartanSO8 lam) 0 3
      simp only [matScale, c8_0_3]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 0 4 = matScale 2 (cartanSO8 lam) 0 4
      simp only [matScale, c8_0_4]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 0 5 = matScale 2 (cartanSO8 lam) 0 5
      simp only [matScale, c8_0_5]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 0 6 = matScale 2 (cartanSO8 lam) 0 6
      simp only [matScale, c8_0_6]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 0 7 = matScale 2 (cartanSO8 lam) 0 7
      simp only [matScale, c8_0_7]; omega
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 1 2 = matScale 2 (cartanSO8 lam) 1 2
      simp only [matScale, c8_1_2]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 1 3 = matScale 2 (cartanSO8 lam) 1 3
      simp only [matScale, c8_1_3]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 1 4 = matScale 2 (cartanSO8 lam) 1 4
      simp only [matScale, c8_1_4]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 1 5 = matScale 2 (cartanSO8 lam) 1 5
      simp only [matScale, c8_1_5]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 1 6 = matScale 2 (cartanSO8 lam) 1 6
      simp only [matScale, c8_1_6]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 1 7 = matScale 2 (cartanSO8 lam) 1 7
      simp only [matScale, c8_1_7]; omega
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 2 3 = matScale 2 (cartanSO8 lam) 2 3
      simp only [matScale, c8_2_3, w_1, iw_0, iw_1, iw_2]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 2 4 = matScale 2 (cartanSO8 lam) 2 4
      simp only [matScale, c8_2_4]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 2 5 = matScale 2 (cartanSO8 lam) 2 5
      simp only [matScale, c8_2_5]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 2 6 = matScale 2 (cartanSO8 lam) 2 6
      simp only [matScale, c8_2_6]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 2 7 = matScale 2 (cartanSO8 lam) 2 7
      simp only [matScale, c8_2_7]; omega
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 3 4 = matScale 2 (cartanSO8 lam) 3 4
      simp only [matScale, c8_3_4]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 3 5 = matScale 2 (cartanSO8 lam) 3 5
      simp only [matScale, c8_3_5]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 3 6 = matScale 2 (cartanSO8 lam) 3 6
      simp only [matScale, c8_3_6]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 3 7 = matScale 2 (cartanSO8 lam) 3 7
      simp only [matScale, c8_3_7]; omega
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 4 5 = matScale 2 (cartanSO8 lam) 4 5
      simp only [matScale, c8_4_5, w_2, iw_0, iw_1, iw_2]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 4 6 = matScale 2 (cartanSO8 lam) 4 6
      simp only [matScale, c8_4_6]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 4 7 = matScale 2 (cartanSO8 lam) 4 7
      simp only [matScale, c8_4_7]; omega
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 5 6 = matScale 2 (cartanSO8 lam) 5 6
      simp only [matScale, c8_5_6]; omega
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 5 7 = matScale 2 (cartanSO8 lam) 5 7
      simp only [matScale, c8_5_7]; omega
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
    · change cartanSO8 (cartanSpinWeights (cartanInvWeights lam)) 6 7 = matScale 2 (cartanSO8 lam) 6 7
      simp only [matScale, c8_6_7, w_3, iw_0, iw_1, iw_2]; omega
  · fin_cases j
    · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim


def testt : Fin 3 → Int := ![3, 5, 9]
def testlam : Fin 4 → Int := cartanSpinWeights testt
def recover (A : Mat 8) : Fin 4 → Int := ![-A 0 1, -A 2 3, -A 4 5, -A 6 7]

theorem testlam_0 : testlam 0 = 17 := by
  rfl

theorem testlam_1 : testlam 1 = 1 := by
  rfl

theorem testlam_2 : testlam 2 = -11 := by
  rfl

theorem testlam_3 : testlam 3 = -7 := by
  rfl

theorem recover_0 (A : Mat 8) : recover A 0 = -A 0 1 := by
  rfl

theorem recover_1 (A : Mat 8) : recover A 1 = -A 2 3 := by
  rfl

theorem recover_2 (A : Mat 8) : recover A 2 = -A 4 5 := by
  rfl

theorem recover_3 (A : Mat 8) : recover A 3 = -A 6 7 := by
  rfl

theorem brcart_0_2 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 0 2 = (lam 1) * A 0 3 + (lam 0) * A 1 2 := by
  simp only [br8, c8_0_2, c8_1_2, c8_2_2, c8_3_2, c8_4_2, c8_5_2, c8_6_2, c8_7_2, c8_0_0, c8_0_1, c8_0_3, c8_0_4, c8_0_5, c8_0_6, c8_0_7]; ring

theorem brcart_0_3 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 0 3 = (-lam 1) * A 0 2 + (lam 0) * A 1 3 := by
  simp only [br8, c8_0_3, c8_1_3, c8_2_3, c8_3_3, c8_4_3, c8_5_3, c8_6_3, c8_7_3, c8_0_0, c8_0_1, c8_0_2, c8_0_4, c8_0_5, c8_0_6, c8_0_7]; ring

theorem brcart_0_4 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 0 4 = (lam 2) * A 0 5 + (lam 0) * A 1 4 := by
  simp only [br8, c8_0_4, c8_1_4, c8_2_4, c8_3_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_5, c8_0_6, c8_0_7]; ring

theorem brcart_0_5 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 0 5 = (-lam 2) * A 0 4 + (lam 0) * A 1 5 := by
  simp only [br8, c8_0_5, c8_1_5, c8_2_5, c8_3_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_6, c8_0_7]; ring

theorem brcart_0_6 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 0 6 = (lam 3) * A 0 7 + (lam 0) * A 1 6 := by
  simp only [br8, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_7]; ring

theorem brcart_0_7 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 0 7 = (-lam 3) * A 0 6 + (lam 0) * A 1 7 := by
  simp only [br8, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7, c8_0_0, c8_0_1, c8_0_2, c8_0_3, c8_0_4, c8_0_5, c8_0_6]; ring

theorem brcart_1_2 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 1 2 = (lam 1) * A 1 3 + (-lam 0) * A 0 2 := by
  simp only [br8, c8_0_2, c8_1_2, c8_2_2, c8_3_2, c8_4_2, c8_5_2, c8_6_2, c8_7_2, c8_1_0, c8_1_1, c8_1_3, c8_1_4, c8_1_5, c8_1_6, c8_1_7]; ring

theorem brcart_1_3 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 1 3 = (-lam 1) * A 1 2 + (-lam 0) * A 0 3 := by
  simp only [br8, c8_0_3, c8_1_3, c8_2_3, c8_3_3, c8_4_3, c8_5_3, c8_6_3, c8_7_3, c8_1_0, c8_1_1, c8_1_2, c8_1_4, c8_1_5, c8_1_6, c8_1_7]; ring

theorem brcart_1_4 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 1 4 = (lam 2) * A 1 5 + (-lam 0) * A 0 4 := by
  simp only [br8, c8_0_4, c8_1_4, c8_2_4, c8_3_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_5, c8_1_6, c8_1_7]; ring

theorem brcart_1_5 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 1 5 = (-lam 2) * A 1 4 + (-lam 0) * A 0 5 := by
  simp only [br8, c8_0_5, c8_1_5, c8_2_5, c8_3_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_6, c8_1_7]; ring

theorem brcart_1_6 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 1 6 = (lam 3) * A 1 7 + (-lam 0) * A 0 6 := by
  simp only [br8, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_7]; ring

theorem brcart_1_7 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 1 7 = (-lam 3) * A 1 6 + (-lam 0) * A 0 7 := by
  simp only [br8, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7, c8_1_0, c8_1_1, c8_1_2, c8_1_3, c8_1_4, c8_1_5, c8_1_6]; ring

theorem brcart_2_4 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 2 4 = (lam 2) * A 2 5 + (lam 1) * A 3 4 := by
  simp only [br8, c8_0_4, c8_1_4, c8_2_4, c8_3_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_5, c8_2_6, c8_2_7]; ring

theorem brcart_2_5 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 2 5 = (-lam 2) * A 2 4 + (lam 1) * A 3 5 := by
  simp only [br8, c8_0_5, c8_1_5, c8_2_5, c8_3_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_6, c8_2_7]; ring

theorem brcart_2_6 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 2 6 = (lam 3) * A 2 7 + (lam 1) * A 3 6 := by
  simp only [br8, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_5, c8_2_7]; ring

theorem brcart_2_7 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 2 7 = (-lam 3) * A 2 6 + (lam 1) * A 3 7 := by
  simp only [br8, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7, c8_2_0, c8_2_1, c8_2_2, c8_2_3, c8_2_4, c8_2_5, c8_2_6]; ring

theorem brcart_3_4 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 3 4 = (lam 2) * A 3 5 + (-lam 1) * A 2 4 := by
  simp only [br8, c8_0_4, c8_1_4, c8_2_4, c8_3_4, c8_4_4, c8_5_4, c8_6_4, c8_7_4, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_5, c8_3_6, c8_3_7]; ring

theorem brcart_3_5 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 3 5 = (-lam 2) * A 3 4 + (-lam 1) * A 2 5 := by
  simp only [br8, c8_0_5, c8_1_5, c8_2_5, c8_3_5, c8_4_5, c8_5_5, c8_6_5, c8_7_5, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_4, c8_3_6, c8_3_7]; ring

theorem brcart_3_6 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 3 6 = (lam 3) * A 3 7 + (-lam 1) * A 2 6 := by
  simp only [br8, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_4, c8_3_5, c8_3_7]; ring

theorem brcart_3_7 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 3 7 = (-lam 3) * A 3 6 + (-lam 1) * A 2 7 := by
  simp only [br8, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7, c8_3_0, c8_3_1, c8_3_2, c8_3_3, c8_3_4, c8_3_5, c8_3_6]; ring

theorem brcart_4_6 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 4 6 = (lam 3) * A 4 7 + (lam 2) * A 5 6 := by
  simp only [br8, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6, c8_4_0, c8_4_1, c8_4_2, c8_4_3, c8_4_4, c8_4_5, c8_4_7]; ring

theorem brcart_4_7 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 4 7 = (-lam 3) * A 4 6 + (lam 2) * A 5 7 := by
  simp only [br8, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7, c8_4_0, c8_4_1, c8_4_2, c8_4_3, c8_4_4, c8_4_5, c8_4_6]; ring

theorem brcart_5_6 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 5 6 = (lam 3) * A 5 7 + (-lam 2) * A 4 6 := by
  simp only [br8, c8_0_6, c8_1_6, c8_2_6, c8_3_6, c8_4_6, c8_5_6, c8_6_6, c8_7_6, c8_5_0, c8_5_1, c8_5_2, c8_5_3, c8_5_4, c8_5_5, c8_5_7]; ring

theorem brcart_5_7 (A : Mat 8) (lam : Fin 4 → Int) : matBracket A (cartanSO8 lam) 5 7 = (-lam 3) * A 5 6 + (-lam 2) * A 4 7 := by
  simp only [br8, c8_0_7, c8_1_7, c8_2_7, c8_3_7, c8_4_7, c8_5_7, c8_6_7, c8_7_7, c8_5_0, c8_5_1, c8_5_2, c8_5_3, c8_5_4, c8_5_5, c8_5_6]; ring

theorem centralizer (A : Mat 8) (hA : IsSkew A) (hB : matBracket A (cartanSO8 testlam) = matZero) : ∃ lam : Fin 4 → Int, A = cartanSO8 lam := by
  refine ⟨recover A, ?_⟩
  apply eq_of_upper hA (cart8_skew _)
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact ((by decide : ¬ ((0 : Fin 8) < 0)) hij).elim
    · change A 0 1 = cartanSO8 (recover A) 0 1
      simp only [c8_0_1, recover_0]; ring
    · change A 0 2 = cartanSO8 (recover A) 0 2
      rw [c8_0_2]
      have h0 := congrFun (congrFun hB (0 : Fin 8)) (3 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 3 = 0 at h0
      simp only [brcart_0_3, testlam_0, testlam_1] at h0
      have h1 := congrFun (congrFun hB (1 : Fin 8)) (2 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 2 = 0 at h1
      simp only [brcart_1_2, testlam_0, testlam_1] at h1
      omega
    · change A 0 3 = cartanSO8 (recover A) 0 3
      rw [c8_0_3]
      have h0 := congrFun (congrFun hB (0 : Fin 8)) (2 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 2 = 0 at h0
      simp only [brcart_0_2, testlam_0, testlam_1] at h0
      have h1 := congrFun (congrFun hB (1 : Fin 8)) (3 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 3 = 0 at h1
      simp only [brcart_1_3, testlam_0, testlam_1] at h1
      omega
    · change A 0 4 = cartanSO8 (recover A) 0 4
      rw [c8_0_4]
      have h0 := congrFun (congrFun hB (0 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 5 = 0 at h0
      simp only [brcart_0_5, testlam_0, testlam_2] at h0
      have h1 := congrFun (congrFun hB (1 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 4 = 0 at h1
      simp only [brcart_1_4, testlam_0, testlam_2] at h1
      omega
    · change A 0 5 = cartanSO8 (recover A) 0 5
      rw [c8_0_5]
      have h0 := congrFun (congrFun hB (0 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 4 = 0 at h0
      simp only [brcart_0_4, testlam_0, testlam_2] at h0
      have h1 := congrFun (congrFun hB (1 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 5 = 0 at h1
      simp only [brcart_1_5, testlam_0, testlam_2] at h1
      omega
    · change A 0 6 = cartanSO8 (recover A) 0 6
      rw [c8_0_6]
      have h0 := congrFun (congrFun hB (0 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 7 = 0 at h0
      simp only [brcart_0_7, testlam_0, testlam_3] at h0
      have h1 := congrFun (congrFun hB (1 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 6 = 0 at h1
      simp only [brcart_1_6, testlam_0, testlam_3] at h1
      omega
    · change A 0 7 = cartanSO8 (recover A) 0 7
      rw [c8_0_7]
      have h0 := congrFun (congrFun hB (0 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 6 = 0 at h0
      simp only [brcart_0_6, testlam_0, testlam_3] at h0
      have h1 := congrFun (congrFun hB (1 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 7 = 0 at h1
      simp only [brcart_1_7, testlam_0, testlam_3] at h1
      omega
  · fin_cases j
    · exact ((by decide : ¬ ((1 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((1 : Fin 8) < 1)) hij).elim
    · change A 1 2 = cartanSO8 (recover A) 1 2
      rw [c8_1_2]
      have h0 := congrFun (congrFun hB (1 : Fin 8)) (3 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 3 = 0 at h0
      simp only [brcart_1_3, testlam_0, testlam_1] at h0
      have h1 := congrFun (congrFun hB (0 : Fin 8)) (2 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 2 = 0 at h1
      simp only [brcart_0_2, testlam_0, testlam_1] at h1
      omega
    · change A 1 3 = cartanSO8 (recover A) 1 3
      rw [c8_1_3]
      have h0 := congrFun (congrFun hB (1 : Fin 8)) (2 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 2 = 0 at h0
      simp only [brcart_1_2, testlam_0, testlam_1] at h0
      have h1 := congrFun (congrFun hB (0 : Fin 8)) (3 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 3 = 0 at h1
      simp only [brcart_0_3, testlam_0, testlam_1] at h1
      omega
    · change A 1 4 = cartanSO8 (recover A) 1 4
      rw [c8_1_4]
      have h0 := congrFun (congrFun hB (1 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 5 = 0 at h0
      simp only [brcart_1_5, testlam_0, testlam_2] at h0
      have h1 := congrFun (congrFun hB (0 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 4 = 0 at h1
      simp only [brcart_0_4, testlam_0, testlam_2] at h1
      omega
    · change A 1 5 = cartanSO8 (recover A) 1 5
      rw [c8_1_5]
      have h0 := congrFun (congrFun hB (1 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 4 = 0 at h0
      simp only [brcart_1_4, testlam_0, testlam_2] at h0
      have h1 := congrFun (congrFun hB (0 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 5 = 0 at h1
      simp only [brcart_0_5, testlam_0, testlam_2] at h1
      omega
    · change A 1 6 = cartanSO8 (recover A) 1 6
      rw [c8_1_6]
      have h0 := congrFun (congrFun hB (1 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 7 = 0 at h0
      simp only [brcart_1_7, testlam_0, testlam_3] at h0
      have h1 := congrFun (congrFun hB (0 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 6 = 0 at h1
      simp only [brcart_0_6, testlam_0, testlam_3] at h1
      omega
    · change A 1 7 = cartanSO8 (recover A) 1 7
      rw [c8_1_7]
      have h0 := congrFun (congrFun hB (1 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 1 6 = 0 at h0
      simp only [brcart_1_6, testlam_0, testlam_3] at h0
      have h1 := congrFun (congrFun hB (0 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 0 7 = 0 at h1
      simp only [brcart_0_7, testlam_0, testlam_3] at h1
      omega
  · fin_cases j
    · exact ((by decide : ¬ ((2 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((2 : Fin 8) < 2)) hij).elim
    · change A 2 3 = cartanSO8 (recover A) 2 3
      simp only [c8_2_3, recover_1]; ring
    · change A 2 4 = cartanSO8 (recover A) 2 4
      rw [c8_2_4]
      have h0 := congrFun (congrFun hB (2 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 5 = 0 at h0
      simp only [brcart_2_5, testlam_1, testlam_2] at h0
      have h1 := congrFun (congrFun hB (3 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 4 = 0 at h1
      simp only [brcart_3_4, testlam_1, testlam_2] at h1
      omega
    · change A 2 5 = cartanSO8 (recover A) 2 5
      rw [c8_2_5]
      have h0 := congrFun (congrFun hB (2 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 4 = 0 at h0
      simp only [brcart_2_4, testlam_1, testlam_2] at h0
      have h1 := congrFun (congrFun hB (3 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 5 = 0 at h1
      simp only [brcart_3_5, testlam_1, testlam_2] at h1
      omega
    · change A 2 6 = cartanSO8 (recover A) 2 6
      rw [c8_2_6]
      have h0 := congrFun (congrFun hB (2 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 7 = 0 at h0
      simp only [brcart_2_7, testlam_1, testlam_3] at h0
      have h1 := congrFun (congrFun hB (3 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 6 = 0 at h1
      simp only [brcart_3_6, testlam_1, testlam_3] at h1
      omega
    · change A 2 7 = cartanSO8 (recover A) 2 7
      rw [c8_2_7]
      have h0 := congrFun (congrFun hB (2 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 6 = 0 at h0
      simp only [brcart_2_6, testlam_1, testlam_3] at h0
      have h1 := congrFun (congrFun hB (3 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 7 = 0 at h1
      simp only [brcart_3_7, testlam_1, testlam_3] at h1
      omega
  · fin_cases j
    · exact ((by decide : ¬ ((3 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((3 : Fin 8) < 3)) hij).elim
    · change A 3 4 = cartanSO8 (recover A) 3 4
      rw [c8_3_4]
      have h0 := congrFun (congrFun hB (3 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 5 = 0 at h0
      simp only [brcart_3_5, testlam_1, testlam_2] at h0
      have h1 := congrFun (congrFun hB (2 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 4 = 0 at h1
      simp only [brcart_2_4, testlam_1, testlam_2] at h1
      omega
    · change A 3 5 = cartanSO8 (recover A) 3 5
      rw [c8_3_5]
      have h0 := congrFun (congrFun hB (3 : Fin 8)) (4 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 4 = 0 at h0
      simp only [brcart_3_4, testlam_1, testlam_2] at h0
      have h1 := congrFun (congrFun hB (2 : Fin 8)) (5 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 5 = 0 at h1
      simp only [brcart_2_5, testlam_1, testlam_2] at h1
      omega
    · change A 3 6 = cartanSO8 (recover A) 3 6
      rw [c8_3_6]
      have h0 := congrFun (congrFun hB (3 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 7 = 0 at h0
      simp only [brcart_3_7, testlam_1, testlam_3] at h0
      have h1 := congrFun (congrFun hB (2 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 6 = 0 at h1
      simp only [brcart_2_6, testlam_1, testlam_3] at h1
      omega
    · change A 3 7 = cartanSO8 (recover A) 3 7
      rw [c8_3_7]
      have h0 := congrFun (congrFun hB (3 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 3 6 = 0 at h0
      simp only [brcart_3_6, testlam_1, testlam_3] at h0
      have h1 := congrFun (congrFun hB (2 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 2 7 = 0 at h1
      simp only [brcart_2_7, testlam_1, testlam_3] at h1
      omega
  · fin_cases j
    · exact ((by decide : ¬ ((4 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((4 : Fin 8) < 4)) hij).elim
    · change A 4 5 = cartanSO8 (recover A) 4 5
      simp only [c8_4_5, recover_2]; ring
    · change A 4 6 = cartanSO8 (recover A) 4 6
      rw [c8_4_6]
      have h0 := congrFun (congrFun hB (4 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 4 7 = 0 at h0
      simp only [brcart_4_7, testlam_2, testlam_3] at h0
      have h1 := congrFun (congrFun hB (5 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 5 6 = 0 at h1
      simp only [brcart_5_6, testlam_2, testlam_3] at h1
      omega
    · change A 4 7 = cartanSO8 (recover A) 4 7
      rw [c8_4_7]
      have h0 := congrFun (congrFun hB (4 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 4 6 = 0 at h0
      simp only [brcart_4_6, testlam_2, testlam_3] at h0
      have h1 := congrFun (congrFun hB (5 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 5 7 = 0 at h1
      simp only [brcart_5_7, testlam_2, testlam_3] at h1
      omega
  · fin_cases j
    · exact ((by decide : ¬ ((5 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((5 : Fin 8) < 5)) hij).elim
    · change A 5 6 = cartanSO8 (recover A) 5 6
      rw [c8_5_6]
      have h0 := congrFun (congrFun hB (5 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 5 7 = 0 at h0
      simp only [brcart_5_7, testlam_2, testlam_3] at h0
      have h1 := congrFun (congrFun hB (4 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 4 6 = 0 at h1
      simp only [brcart_4_6, testlam_2, testlam_3] at h1
      omega
    · change A 5 7 = cartanSO8 (recover A) 5 7
      rw [c8_5_7]
      have h0 := congrFun (congrFun hB (5 : Fin 8)) (6 : Fin 8)
      change matBracket A (cartanSO8 testlam) 5 6 = 0 at h0
      simp only [brcart_5_6, testlam_2, testlam_3] at h0
      have h1 := congrFun (congrFun hB (4 : Fin 8)) (7 : Fin 8)
      change matBracket A (cartanSO8 testlam) 4 7 = 0 at h1
      simp only [brcart_4_7, testlam_2, testlam_3] at h1
      omega
  · fin_cases j
    · exact ((by decide : ¬ ((6 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((6 : Fin 8) < 6)) hij).elim
    · change A 6 7 = cartanSO8 (recover A) 6 7
      simp only [c8_6_7, recover_3]; ring
  · fin_cases j
    · exact ((by decide : ¬ ((7 : Fin 8) < 0)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 1)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 2)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 3)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 4)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 5)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 6)) hij).elim
    · exact ((by decide : ¬ ((7 : Fin 8) < 7)) hij).elim

theorem max_cart8 (A : Mat 8) (hA : InSO8 A)
    (hB : ∀ lam : Fin 4 → Int, matBracket A (cartanSO8 lam) = matZero) :
    ∃ lam : Fin 4 → Int, A = cartanSO8 lam :=
  centralizer A hA (hB testlam)

theorem max_cart7 (A : Mat 8) (hA : InSpin7 A)
    (hB : ∀ t : Fin 3 → Int, matBracket A (spinEmb (cartanSO7 t)) = matZero) :
    ∃ lam : Fin 4 → Int, lam 0 + lam 1 + lam 2 + lam 3 = 0 ∧ A = cartanSO8 lam := by
  have h := hB testt
  rw [cart_image] at h
  obtain ⟨lam, hlam⟩ := centralizer A hA.1 h
  refine ⟨lam, ?_, hlam⟩
  rw [hlam] at hA
  exact (cart8_spin_sum lam).1 hA


def witlam : Fin 4 → Int := ![1, -1, 0, 0]
theorem wit_su_nonzero : ∃ A : Mat 8, InSU4 A ∧ A ≠ matZero := by
  refine ⟨cartanSO8 witlam, (cart8_spin_su _).1 ((cart8_spin_sum _).2 (by decide)), ?_⟩
  intro h
  have hh := congrFun (congrFun h (0 : Fin 8)) (1 : Fin 8)
  change (-1 : Int) = 0 at hh
  omega

def witX : Mat 7 := fun i j => if i = 0 ∧ j = 6 then 1 else if i = 6 ∧ j = 0 then -1 else 0

theorem wit_spin_not_su : ∃ A : Mat 8, InSpin7 A ∧ ¬ InSU4 A := by
  refine ⟨spinEmb witX, emb_spin _, ?_⟩
  have hx : IsSkew witX := by
    change matTrans witX = matNeg witX
    decide
  intro h
  have hh := ((emb_su witX hx).1 h).2 0
  change (1 : Int) = 0 at hh
  omega

theorem wit_u_not_spin : ∃ A : Mat 8, InU4 A ∧ ¬ InSpin7 A := by
  refine ⟨cartanSO8 (fun _ => 1), cart8_u _, ?_⟩
  intro h
  have hh := (cart8_spin_sum _).1 h
  change (4 : Int) = 0 at hh
  omega

theorem wit_so_not_both : ∃ A : Mat 8, InSO8 A ∧ ¬ InSpin7 A ∧ ¬ InU4 A := by
  refine ⟨cliffG 0, gskew_0, ?_, ?_⟩
  · intro h
    have hh := h.2 0
    rw [gsquare_0] at hh
    change (-8 : Int) = 0 at hh
    omega
  · intro h
    have hh := congrFun (congrFun h.2 (0 : Fin 8)) (4 : Fin 8)
    change matBracket (cliffG 0) (cliffG 6) 0 4 = 0 at hh
    have hne : matBracket (cliffG 0) (cliffG 6) 0 4 ≠ 0 := by decide
    exact hne hh


end OMA.Aux_mo_208911

open OMA.S_mo_208911 OMA.Aux_mo_208911 in
theorem OMA.solution : type_of% @OMA.S_mo_208911.main := by
  exact ⟨
    ⟨cliff_square, cliff_anti,
      fun X Y hX hY => ⟨emb_spin X, emb_bracket X Y hX hY, proj_emb X hX⟩⟩,
    ⟨fun A hA => ⟨proj_skew A, decomp A hA, spin_iff_decomp A hA⟩,
      spin_bracket, su_bracket⟩,
    ⟨su_spin, emb_su, wit_su_nonzero, wit_spin_not_su, wit_u_not_spin, wit_so_not_both⟩,
    ⟨fun t s => ⟨cart7_skew t, cart7_bracket t s, cart_image t⟩,
      fun lam mu => ⟨cart8_u lam, cart8_bracket lam mu, cart8_spin_su lam, cart8_spin_sum lam⟩,
      cart_inv, max_cart8, max_cart7⟩⟩
