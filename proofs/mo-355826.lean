-- Upstream: statements/mo-355826.lean (declaration OMA.S_mo_355826.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_355826
import Mathlib

open OMA.S_mo_355826

theorem OMA.solution : type_of% @OMA.S_mo_355826.main := by
  intro n R1 R2 Ric T h1 h2
  have e1 : (∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, R1 j k p j * T k p) = ∑ k : Fin n, ∑ p : Fin n, Ric p k * T k p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← h1 k p, Finset.sum_mul]
  have e2 : (∑ j : Fin n, ∑ k : Fin n, ∑ q : Fin n, R2 j k k q * T q j) = ∑ j : Fin n, ∑ q : Fin n, Ric j q * T q j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← h2 j q, Finset.sum_mul]
  rw [e1, e2, sub_eq_zero, Finset.sum_comm]
