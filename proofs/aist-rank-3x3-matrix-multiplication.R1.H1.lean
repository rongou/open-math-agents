import OMAReductions.R_aist_rank_3x3_matrix_multiplication_R1
import Mathlib

-- A rank decomposition of the 3x3 matrix-multiplication tensor gives the bilinear algorithm.

namespace OMA.P_MM3R1H1


theorem mm_sum {R : Type*} [CommSemiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (i k : Fin n) :
    (A * B) i k = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : R) else 0) * (A p.1 p.2 * B q.1 q.2) := by
  rw [Matrix.mul_apply]
  have hq : ∀ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : R) else 0) * (A p.1 p.2 * B q.1 q.2) =
      if i = p.1 then A p.1 p.2 * B p.2 k else 0 := by
    intro p
    rw [Finset.sum_eq_single (p.2, k)]
    · by_cases h : i = p.1 <;> simp [h]
    · intro q _ hq
      have hn : ¬ (p.2 = q.1 ∧ q.2 = k ∧ i = p.1) := by
        rintro ⟨h1, h2, -⟩
        exact hq (Prod.ext h1.symm h2)
      simp [hn]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun p _ => hq p, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem h1r : OMA.R_aist_rank_3x3_matrix_multiplication_R1.H1 := by
  intro R u v w hdec A B i k
  rw [mm_sum A B i k]
  symm
  calc ∑ r : Fin R, w r k i * (∑ p : Fin 3 × Fin 3, u r p.1 p.2 * A p.1 p.2) *
        (∑ p : Fin 3 × Fin 3, v r p.1 p.2 * B p.1 p.2)
      = ∑ r : Fin R, ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          (u r p.1 p.2 * v r q.1 q.2 * w r k i) * (A p.1 p.2 * B q.1 q.2) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, ∑ r : Fin R,
          (u r p.1 p.2 * v r q.1 q.2 * w r k i) * (A p.1 p.2 * B q.1 q.2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, hdec]

end OMA.P_MM3R1H1

theorem OMA.solution : OMA.R_aist_rank_3x3_matrix_multiplication_R1.H1 := OMA.P_MM3R1H1.h1r
