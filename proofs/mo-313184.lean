import OMAStatements.S_mo_313184
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_313184

namespace OMA.X313184

lemma mm (m n p : ℕ) (M : Matrix (Fin m) (Fin n) ℚ) (N : Matrix (Fin n) (Fin p) ℚ) :
    matMul m n p M N = M * N := by
  funext i k; simp [matMul, Matrix.mul_apply]

lemma one_eq : (fun i j : Fin 3 => if i = j then (1:ℚ) else 0) = (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  funext i j; simp [Matrix.one_apply]

def C0 : Fin 3 → Fin 3 → ℚ := fun i j => if i = 2 ∧ j = 1 then 1 else 0

lemma c1 : matMul 3 3 3 X_A C0 + matMul 3 3 3 C0 X_I = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, X_A, X_I, C0]

lemma c2 : matMul 3 3 3 C0 Y_I = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, Y_I, C0]

lemma c3 : matMul 3 3 3 Y_A C0 = 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, Fin.sum_univ_three, Y_A, C0]

lemma nocob (S : Fin 3 → Fin 3 → ℚ)
    (h1 : C0 = matMul 3 3 3 S X_I - matMul 3 3 3 X_A S)
    (h2 : (0 : Fin 3 → Fin 3 → ℚ) = matMul 3 3 3 S Y_I - matMul 3 3 3 Y_A S) : False := by
  have a := congrFun (congrFun h1 2) 1
  have b := congrFun (congrFun h1 1) 2
  have c := congrFun (congrFun h2 2) 2
  simp [matMul, Fin.sum_univ_three, X_A, X_I, Y_A, Y_I, C0] at a b c
  linarith

lemma part5 : ¬ Ext1Zero 3 3 X_I Y_I X_A Y_A := by
  intro h
  obtain ⟨S, h1, h2⟩ := h C0 0 c1 (by rw [c2]; funext i j; simp [matMul])
    (by rw [c3]; funext i j; simp [matMul])
    (by funext i j; simp [matMul])
  exact nocob S h1 h2

lemma part1 :
    ((∀ a b c : Fin 3 → ℚ,
        algMul (algMul a b) c = algMul a (algMul b c) ∧
        algMul a b = algMul b a ∧
        algMul algOne a = a) ∧
     (∀ a : Fin 3 → ℚ, a 0 ≠ 0 → ∃ b : Fin 3 → ℚ, algMul a b = algOne) ∧
     (∀ a b : Fin 3 → ℚ, a 0 = 0 → b 0 = 0 → algMul a b = 0) ∧
     isRadSqZeroMod 3 X_A Y_A ∧
     isRadSqZeroMod 3 X_I Y_I) := by
  refine ⟨fun a b c => ⟨?_, ?_, ?_⟩, fun a ha => ?_, fun a b ha hb => ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [algMul] <;> ring
  · funext i; fin_cases i <;> simp [algMul] <;> ring
  · funext i; fin_cases i <;> simp [algMul, algOne]
  · refine ⟨![1 / a 0, -a 1 / a 0 ^ 2, -a 2 / a 0 ^ 2], ?_⟩
    funext i; fin_cases i <;> simp [algMul, algOne] <;> field_simp <;> ring
  · funext i; fin_cases i <;> simp [algMul, ha, hb]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, Fin.sum_univ_three, X_A, Y_A]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i j <;> fin_cases i <;> fin_cases j <;>
      simp [matMul, Fin.sum_univ_three, X_I, Y_I]

lemma part2 : ∀ (F G : Fin 3 → Fin 3 → ℚ),
      isModHom 3 3 X_A Y_A X_I Y_I F →
      matMul 3 3 3 G F ≠ (fun i j => if i = j then 1 else 0) := by
  rintro F G ⟨hx, hy⟩ h
  have e1 := congrFun (congrFun hx 1) 0
  have e2 := congrFun (congrFun hx 2) 0
  have e3 := congrFun (congrFun hy 1) 0
  have e4 := congrFun (congrFun hy 2) 0
  have g1 := congrFun (congrFun h 1) 1
  have g2 := congrFun (congrFun h 1) 2
  have g3 := congrFun (congrFun h 2) 1
  have g4 := congrFun (congrFun h 2) 2
  simp [matMul, Fin.sum_univ_three, X_A, Y_A, X_I, Y_I] at e1 e2 e3 e4 g1 g2 g3 g4
  rw [e1, e2] at g1 g3
  rw [e3, e4] at g2 g4
  have : (1:ℚ) = 0 := by
    linear_combination (-(G 2 0 * F 0 2)) * g1 - g4 + (G 2 0 * F 0 1) * g2
  norm_num at this


lemma part3 : ∀ (n : ℕ) (X_N Y_N : Fin n → Fin n → ℚ),
      isRadSqZeroMod n X_N Y_N → Ext1Zero 3 n X_A Y_A X_N Y_N := by
  intro n XN YN _ CX CY h1 h2 h3 h4
  refine ⟨fun i j => ![0, CX i 0, CY i 0] j, ?_, ?_⟩ <;> funext i j
  · have a1 := congrFun (congrFun h1 i) 0
    have a2 := congrFun (congrFun h2 i) 0
    simp [matMul, Fin.sum_univ_three, X_A, Y_A] at a1 a2
    fin_cases j <;> simp [matMul, Fin.sum_univ_three, X_A] <;> linarith
  · have a3 := congrFun (congrFun h3 i) 0
    have a4 := congrFun (congrFun h4 i) 0
    simp [matMul, Fin.sum_univ_three, X_A, Y_A] at a3 a4
    fin_cases j <;> simp [matMul, Fin.sum_univ_three, Y_A] <;> linarith

lemma part4 : ∀ (m : ℕ) (X_M Y_M : Fin m → Fin m → ℚ),
      isRadSqZeroMod m X_M Y_M → Ext1Zero m 3 X_M Y_M X_I Y_I := by
  intro m XM YM _ CX CY h1 h2 h3 h4
  refine ⟨fun i j => ![0, -CX 0 j, -CY 0 j] i, ?_, ?_⟩ <;> funext i j
  · have a1 := congrFun (congrFun h1 0) j
    have a3 := congrFun (congrFun h3 0) j
    simp [matMul, Fin.sum_univ_three, X_I, Y_I] at a1 a3
    fin_cases i <;> simp [matMul, Fin.sum_univ_three, X_I] <;> linarith
  · have a2 := congrFun (congrFun h2 0) j
    have a4 := congrFun (congrFun h4 0) j
    simp [matMul, Fin.sum_univ_three, X_I, Y_I] at a2 a4
    fin_cases i <;> simp [matMul, Fin.sum_univ_three, Y_I] <;> linarith


lemma core (t : ℕ) (XT YT : Matrix (Fin t) (Fin t) ℚ) (ιA ιD : Matrix (Fin t) (Fin 3) ℚ)
    (πA πD : Matrix (Fin 3) (Fin t) ℚ) (XA YA XI YI C : Matrix (Fin 3) (Fin 3) ℚ)
    (hιAx : ιA * XA = XT * ιA) (hιAy : ιA * YA = YT * ιA)
    (hπAx : πA * XT = XA * πA) (hπAy : πA * YT = YA * πA)
    (hιDx : ιD * XI = XT * ιD) (hιDy : ιD * YI = YT * ιD)
    (hπDx : πD * XT = XI * πD) (hπDy : πD * YT = YI * πD)
    (hA : πA * ιA = 1) (hD : πD * ιD = 1)
    (k1 : XA * C + C * XI = 0) (k2 : C * YI = 0) (k3 : YA * C = 0)
    (nc : ∀ S : Matrix (Fin 3) (Fin 3) ℚ, C = S * XI - XA * S → 0 = S * YI - YA * S → False)
    (h : ∀ CX CY : Matrix (Fin t) (Fin t) ℚ, XT * CX + CX * XT = 0 → XT * CY + CX * YT = 0 →
      YT * CX + CY * XT = 0 → YT * CY + CY * YT = 0 →
      ∃ S : Matrix (Fin t) (Fin t) ℚ, CX = S * XT - XT * S ∧ CY = S * YT - YT * S) : False := by
  obtain ⟨S, hS1, hS2⟩ := h (ιA * C * πD) 0
    (by
      calc XT * (ιA * C * πD) + ιA * C * πD * XT
          = (XT * ιA) * C * πD + ιA * C * (πD * XT) := by simp [Matrix.mul_assoc]
        _ = ιA * (XA * C + C * XI) * πD := by
          rw [← hιAx, hπDx]; simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
        _ = 0 := by rw [k1]; simp)
    (by
      calc XT * 0 + ιA * C * πD * YT = ιA * (C * YI) * πD := by
            simp [Matrix.mul_assoc, hπDy]
        _ = 0 := by rw [k2]; simp)
    (by
      calc YT * (ιA * C * πD) + 0 * XT = ((YT * ιA) * C) * πD := by simp [Matrix.mul_assoc]
        _ = ιA * (YA * C) * πD := by rw [← hιAy]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [k3]; simp)
    (by simp)
  apply nc (πA * S * ιD)
  · calc C = (πA * ιA) * C * (πD * ιD) := by rw [hA, hD]; simp
      _ = πA * (ιA * C * πD) * ιD := by simp [Matrix.mul_assoc]
      _ = πA * (S * XT - XT * S) * ιD := by rw [hS1]
      _ = πA * S * (XT * ιD) - (πA * XT) * S * ιD := by
          simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by rw [← hιDx, hπAx]; simp [Matrix.mul_assoc]
  · calc (0 : Matrix (Fin 3) (Fin 3) ℚ) = πA * (S * YT - YT * S) * ιD := by rw [← hS2]; simp
      _ = πA * S * (YT * ιD) - (πA * YT) * S * ιD := by
          simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = _ := by rw [← hιDy, hπAy]; simp [Matrix.mul_assoc]

lemma part6 : ∀ (t : ℕ) (X_T Y_T : Fin t → Fin t → ℚ),
      isDirectSummand 3 t X_A Y_A X_T Y_T →
      isDirectSummand 3 t X_I Y_I X_T Y_T →
      ¬ Ext1Zero t t X_T Y_T X_T Y_T := by
  rintro t XT YT ⟨ιA, πA, ⟨hιAx, hιAy⟩, ⟨hπAx, hπAy⟩, hA⟩ ⟨ιD, πD, ⟨hιDx, hιDy⟩, ⟨hπDx, hπDy⟩, hD⟩ h
  rw [one_eq] at hA hD
  exact core t XT YT ιA ιD πA πD X_A Y_A X_I Y_I C0 hιAx hιAy hπAx hπAy hιDx hιDy hπDx hπDy
    hA hD c1 c2 c3 nocob h

end OMA.X313184

theorem OMA.solution : type_of% @OMA.S_mo_313184.main :=
  ⟨OMA.X313184.part1, OMA.X313184.part2, OMA.X313184.part3, OMA.X313184.part4,
    OMA.X313184.part5, OMA.X313184.part6⟩
