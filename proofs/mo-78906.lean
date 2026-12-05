import OMAStatements.S_mo_78906
import Mathlib

open MvPolynomial OMA.S_mo_78906 in
theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  classical
  have hnone : ∀ B : Finset (Fin (a * b)), blockDegree B none = 1 := by
    intro B
    simp [blockDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hsome : ∀ (B : Finset (Fin (a * b))) (i : Fin (a * b)),
      blockDegree B (some i) = if i ∈ B then 1 else 0 := by
    intro B i
    simp [blockDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have key : ∀ P : Finset (Finset (Fin (a * b))),
      (∑ B ∈ P, blockDegree B = targetDegree a (a * b)) ↔
        (P.card = a ∧ ∀ i, (P.filter (fun B => i ∈ B)).card = 1) := by
    intro P
    rw [DFunLike.ext_iff, Option.forall]
    simp [Finsupp.finsetSum_apply, hnone, hsome, targetDegree, Finsupp.single_apply]
  unfold generatingPolynomial partitions
  rw [Finset.prod_one_add, coeff_sum]
  simp_rw [← monomial_sum_one, coeff_monomial]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  apply Finset.filter_congr
  intro P _
  exact key P
