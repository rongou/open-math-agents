import OMAStatements.S_mo_331472
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_331472.main := fun n z => ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _),
  fun σ => Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (z i)), fun t => by
    unfold OMA.S_mo_331472.divisorPolynomial
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]⟩
