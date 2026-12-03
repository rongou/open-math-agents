import OMAStatements.S_mo_67131
import Mathlib

open scoped BigOperators
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_67131.main := by
  classical
  intro r m f hf
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hab : a * b ≠ b * a := by decide
  let A (i : Fin r) : Fin r → Equiv.Perm (Fin 3) := Pi.mulSingle i a
  let B (i : Fin r) : Fin r → Equiv.Perm (Fin 3) := Pi.mulSingle i b
  let M (x : Fin r → Equiv.Perm (Fin 3)) : Matrix (Fin m) (Fin m) ℂ := (f x).val
  have hm (x y) : M (x*y) = M x * M y := by simp [M]
  have inj : Function.Injective M := fun x y h => hf (Subtype.ext h)
  have comm (i j : Fin r) (h : i ≠ j) : M (A i) * M (B j) = M (B j) * M (A i) := by
    rw [← hm, ← hm]; congr 1; funext k; by_cases hk : k = i
    · subst k; simp [A,B,Pi.mulSingle_eq_of_ne h]
    · simp [A,B,Pi.mulSingle_eq_of_ne hk]
  have nc (i : Fin r) : M (A i) * M (B i) ≠ M (B i) * M (A i) := by
    rw [← hm, ← hm]; intro h; apply hab; simpa [A,B] using congrFun (inj h) i
  have li : LinearIndependent ℂ (fun i => M (A i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have H := congrArg (fun X : Matrix (Fin m) (Fin m) ℂ => X * M (B i) - M (B i) * X) hg
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, zero_mul, mul_zero, sub_zero, ← Finset.sum_sub_distrib, ← smul_sub] at H
    rw [Finset.sum_eq_single i] at H
    · exact (smul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr (nc i))
    · intro j _ hj; simp [comm j i hj]
    · simp
  have hr := li.fintype_card_le_finrank
  rw [Module.finrank_matrix] at hr
  simpa using hr
