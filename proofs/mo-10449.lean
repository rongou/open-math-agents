import OMAStatements.S_mo_10449
import Mathlib

-- Problem: mo-10449, a nontrivial finite algebra over a finite ring has a monic polynomial without roots
-- Upstream: formal-conjectures statements/mo-10449.lean:0 (declaration OMA.S_mo_10449.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: B is finite; take p = prod over b of (X - b), plus 1. Every value of p is 1.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  haveI : Finite B := Module.finite_of_finite A
  cases nonempty_fintype B
  have hm : (∏ b : B, (X - C b)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)
  have hd : (∏ b : B, (X - C b)).natDegree = Fintype.card B := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
    simp
  refine ⟨(∏ b : B, (X - C b)) + 1, ?_, ?_⟩
  · apply hm.add_of_left
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast Fintype.card_pos
  · intro b
    rw [Polynomial.eval_add, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ b) (by simp), zero_add, Polynomial.eval_one]
    exact one_ne_zero
