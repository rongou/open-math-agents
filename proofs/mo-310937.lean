import OMAStatements.S_mo_310937
import Mathlib
open OMA.S_mo_310937 MvPolynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310937.main) := by
  rintro ⟨e⟩
  have hX (i : Fin 2) : X i ∈ monomialIdeal := Ideal.subset_span ⟨Finsupp.single i 1, fun x hx => by fin_cases i <;> simpa using hx.2 _, rfl⟩
  have k (p : MvPolynomial (Fin 2) ℂ) : p - C (constantCoeff p) ∈ monomialIdeal := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa [add_sub_add_comm] using add_mem hp hq
    | mul_X p i hp => simpa using monomialIdeal.mul_mem_left p (hX i)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e.symm DualNumber.eps)
  have := congrArg (fun q => (e q).snd) (hp.symm.trans (Ideal.Quotient.eq.2 (le_sup_right (a := linearIdeal) (k p))))
  rw [← algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgEquiv.commutes] at this
  simp [TrivSqZeroExt.algebraMap_eq_inl] at this
