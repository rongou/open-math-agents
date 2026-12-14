import OMAStatements.S_mo_188685
import Mathlib.Tactic.Ring

open OMA.S_mo_188685

namespace OMA.P_mo_188685

private lemma isHomogeneous_linear {R : Type} [CommRing R] (a b : R) :
    (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
  have h0 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2)).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) a).mul (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
  have h1 : (MvPolynomial.C b * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) b).mul (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
  exact h0.add h1

private lemma matSubst_monomial {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (m : Fin 2 →₀ ℕ) (c : R) :
    matSubst M (MvPolynomial.monomial m c) =
      MvPolynomial.C c *
        (MvPolynomial.C (M 0 0) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (M 0 1) * MvPolynomial.X (1 : Fin 2)) ^ m 0 *
        (MvPolynomial.C (M 1 0) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (M 1 1) * MvPolynomial.X (1 : Fin 2)) ^ m 1 := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : matSubst M (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [matSubst]
  rw [hC, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    map_mul, map_pow, map_pow]
  simp only [matSubst, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, mul_assoc]

end OMA.P_mo_188685

theorem OMA.solution : type_of% @OMA.S_mo_188685.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro M d P hP
    rw [P.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    rw [OMA.P_mo_188685.matSubst_monomial]
    have hdeg : m 0 + m 1 = d := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two] at h
      simpa using h
    have hC : (MvPolynomial.C (P.coeff m) : MvPolynomial (Fin 2) R).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C (Fin 2) _
    have h0 :
        ((MvPolynomial.C (M 0 0) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (M 0 1) * MvPolynomial.X (1 : Fin 2)) ^ m 0).IsHomogeneous (m 0) := by
      simpa using (OMA.P_mo_188685.isHomogeneous_linear (M 0 0) (M 0 1)).pow (m 0)
    have h1 :
        ((MvPolynomial.C (M 1 0) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (M 1 1) * MvPolynomial.X (1 : Fin 2)) ^ m 1).IsHomogeneous (m 1) := by
      simpa using (OMA.P_mo_188685.isHomogeneous_linear (M 1 0) (M 1 1)).pow (m 1)
    have hprod := (hC.mul h0).mul h1
    simpa [hdeg] using hprod
  · intro P
    have heq : matSubst (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [matSubst]
    exact AlgHom.congr_fun heq P
  · intro M₁ M₂ P
    have heq : matSubst (M₁ * M₂) = (matSubst M₂).comp (matSubst M₁) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;>
        simp [matSubst, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul] <;> ring
    exact AlgHom.congr_fun heq P
