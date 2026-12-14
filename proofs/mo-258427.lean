import OMAStatements.S_mo_258427
import Mathlib
open Matrix OMA.S_mo_258427
theorem OMA.solution : type_of% @OMA.S_mo_258427.main := by
  refine ⟨fun R _ m n k => ⟨fun A B => ?_, fun A B => ?_⟩, fun R _ m n A B => trace_mul_comm A B, of fun _ _ => 2, fun n A B h => ?_, fun n A B h => ?_, by rintro ⟨U, hU, _⟩; have e := congrArg (· 0 0) hU; simp [mul_apply] at e⟩
  · have h (C : Matrix (Fin m ⊕ Fin n) (Fin k) R) : compose (fromCols (1 : Matrix (Fin m) (Fin m) R) 0) C = C.toRows₁ ∧ compose (fromCols 0 (1 : Matrix (Fin n) (Fin n) R)) C = C.toRows₂ := by
      constructor <;> ext i j <;> simp [compose, Fintype.sum_sum_type, Matrix.one_apply, toRows₁, toRows₂, ite_mul]
    exact ⟨fromRows A B, h _, fun C ⟨hA, hB⟩ => by rw [← fromRows_toRows C, ← (h C).1, ← (h C).2, hA, hB]⟩
  · have h (C : Matrix (Fin k) (Fin m ⊕ Fin n) R) : compose C (fromRows (1 : Matrix (Fin m) (Fin m) R) 0) = C.toCols₁ ∧ compose C (fromRows 0 (1 : Matrix (Fin n) (Fin n) R)) = C.toCols₂ := by
      constructor <;> ext i j <;> simp [compose, Fintype.sum_sum_type, Matrix.one_apply, toCols₁, toCols₂, mul_ite, eq_comm]
    exact ⟨fromCols A B, h _, fun C ⟨hA, hB⟩ => by rw [← fromCols_toCols C, ← (h C).1, ← (h C).2, hA, hB]⟩
  · ext i j; obtain rfl := Subsingleton.elim i 0; have e := congrArg (· 0 j) h; simp [mul_apply] at e; omega
  · ext i j; obtain rfl := Subsingleton.elim j 0; have e := congrArg (· i 0) h; simp [mul_apply] at e; omega
