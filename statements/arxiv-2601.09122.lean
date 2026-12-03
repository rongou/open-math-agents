import Mathlib

/-!
# An entrywise norm bound for repeated outer products

Ruchira Ray, Marco Avella Medina and Cynthia Rush,
*Statistical Guarantees for Data-driven Posterior Tempering*, Appendix B.1,
Lemma 7, with the entrywise norm from equation (5).
https://arxiv.org/abs/2601.09122

The entrywise 1-norm of the k-fold outer product of a real p-vector is
bounded by its Euclidean norm to the kth power times p to the k/2.
An index tuple is represented by a function from Fin k to Fin p.
-/

namespace OMA.S_arxiv_2601_09122

open scoped BigOperators

theorem main : ∀ (p k : ℕ) (v : Fin p → ℝ),
    (∑ a : Fin k → Fin p, |∏ j : Fin k, v (a j)|) ≤
      (p : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt (∑ i : Fin p, v i ^ 2)) ^ k := by
  sorry

end OMA.S_arxiv_2601_09122
