import OMAStatements.S_mo_422238
import Mathlib
open OMA.S_mo_422238
theorem OMA.solution : type_of% @OMA.S_mo_422238.main := by
  constructor
  swap
  · refine ⟨![0,0,0,1], rfl, rfl, ?_⟩
    intro H
    have h := congrFun H 0
    change -(1 : ℝ) - 1 = 0 at h
    norm_num at h
  intro A _ n _ D p φ G S hD hG hv hS
  dsimp only
  let C := fun (a b : Fin 2) (k : Fin n) => ∑ i, ∑ j, G k i j * (D a (φ i) * D b (φ j))
  have swap (a b : Fin 2) (k : Fin n) : C b a k = - C a b k := by
    unfold C
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hG k j i, hv b a j i, mul_neg]
  have symmSum (a b : Fin 2) (k : Fin n) : cov D (fun t i => D t (φ i)) G a b k + cov D (fun t i => D t (φ i)) G b a k = -(2 * p a b (φ k)) := by
    change D a (D b (φ k)) + C a b k + (D b (D a (φ k)) + C b a k) = _
    rw [swap a b k, ← hD]
    abel
  refine ⟨symmSum, ?_, ?_, ?_⟩
  · intro a b k
    unfold hess
    have e := (symmSum a b k).trans (hS a b k).symm
    linear_combination (norm := abel) e
  · intro a b k
    simp [cov]
  · intro k
    change D 0 (D 1 (φ k)) + C 0 1 k - (D 1 (D 0 (φ k)) + C 1 0 k) = _ + 2 * C 0 1 k
    rw [swap 0 1 k, two_mul]
    abel
