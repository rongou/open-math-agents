import OMAStatements.S_mo_78906
import Mathlib

open MvPolynomial OMA.S_mo_78906

private lemma pm {n : ℕ} (P : Finset (Finset (Fin n))) :
    (∏ B ∈ P, monomial (blockDegree B) (1 : ℕ)) = monomial (∑ B ∈ P, blockDegree B) 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert B P h ih => simp [h, ih, monomial_mul]

private lemma deg {a n : ℕ} (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B) = targetDegree a n ↔ P.card = a ∧ ∀ i, (P.filter (fun B => i ∈ B)).card = 1 := by
  classical
  rw [Finsupp.ext_iff, Option.forall]
  simp [blockDegree, targetDegree, Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  classical
  intro a b _ _
  simp only [generatingPolynomial, Finset.prod_one_add, pm, coeff_sum, coeff_monomial, deg, Finset.sum_boole, Nat.cast_id, partitions]
