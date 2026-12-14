import OMAStatements.S_mo_138010
import Mathlib

-- Problem mo-138010: the guess fails already for one variable.
-- Take f_0 = 1 and f_j = (X - 1)(X - 2) for j ≥ 1. Every f_j takes the same value at 1 and
-- at 2, so all P_m agree on the tuples (1) and (2), which are not permutations of each other.

open OMA.S_mo_138010 Polynomial

namespace OMA.P_mo_138010

noncomputable def g (j : ℕ) : Polynomial ℤ :=
  if j = 0 then 1 else (X - C 1) * (X - C 2)

lemma g_eval (j : ℕ) : (g j).eval 1 = (g j).eval 2 := by
  unfold g
  split_ifs <;> simp

lemma g_deg : 0 < (g 1).natDegree := by
  unfold g
  rw [if_neg (by norm_num)]
  have h : ((X - C 1) * (X - C 2) :
      Polynomial ℤ).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero (1 : ℤ))
      (X_sub_C_ne_zero (2 : ℤ))]
    rw [natDegree_X_sub_C, natDegree_X_sub_C]
  omega

end OMA.P_mo_138010

open OMA.P_mo_138010 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138010.main) := by
  intro h
  obtain ⟨σ, hσ⟩ := h g (by simp [g]) ⟨1, g_deg⟩ 1 (fun _ => 1) (fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun m => by
      unfold P
      refine Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
      push_cast
      exact g_eval (k i))
  have := congrFun hσ 0
  simp at this

