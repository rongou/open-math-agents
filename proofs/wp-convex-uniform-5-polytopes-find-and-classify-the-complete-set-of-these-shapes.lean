import OMAStatements.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes
import Mathlib

/-!
# The regular 5-simplex: vertices `5 e_i - (1, …, 1)` in `ℝ⁶`

* Each vertex has coordinate sum `5 - 5 = 0`.
* Coordinate `j` of `∑ c_i • v_i` is `6 c_j - ∑ c_i`, so the vertices are affinely independent.
* `‖v_i - v_j‖² = 6² + 6² = 72` for `i ≠ j`.
* The transposition `(i j)` permutes coordinates and maps `v_j` to `v_i`.
-/

namespace OMA.P5simplex

open OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

theorem main' :
    (∀ i : Fin 6, ∑ j, vertex i j = 0) ∧
    (∀ c : Fin 6 → ℝ, (∑ i, c i)=0 → (∑ i, c i • vertex i)=0 → ∀ i, c i=0) ∧
    (∀ i j : Fin 6, i ≠ j → ∑ k, (vertex i k-vertex j k)^2=72) ∧
    (∀ i j : Fin 6, ∃ σ : Equiv.Perm (Fin 6), ∀ k, vertex i k = vertex j (σ k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [vertex, Fin.sum_univ_six] <;> norm_num
  · intro c h1 h2 j
    have hj := congrFun h2 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    simp only [Fin.sum_univ_six] at h1 hj
    fin_cases j <;> simp [vertex] at hj ⊢ <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [vertex, Fin.sum_univ_six] <;> norm_num
  · intro i j
    refine ⟨Equiv.swap i j, fun k => ?_⟩
    unfold vertex
    split_ifs with h1 h2 <;> simp_all [(by
      rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm] :
      (j = Equiv.swap i j k) ↔ (i = k))]

end OMA.P5simplex

theorem OMA.solution : type_of% @OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes.main := OMA.P5simplex.main'

