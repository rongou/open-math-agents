import OMAStatements.S_mo_283398

open OMA.S_mo_283398

namespace OMA.P_mo_283398

theorem pivot_eq (F : Q) (hF : cone F = MvPolynomial.X 2 ^ 2) (r : Fin 3 → R) :
    pivot r F = Polynomial.X * Polynomial.C (r 2 * r 2) := by
  apply Polynomial.expand_injective (R := R) (n := 2) (by norm_num)
  have h : ((Polynomial.expand R 2).restrictScalars ℂ).comp (pivot r) =
      (MvPolynomial.aeval (fun i => (Polynomial.X : Polynomial R) * Polynomial.C (r i))).comp cone := by
    apply MvPolynomial.algHom_ext
    intro p
    simp only [AlgHom.comp_apply, pivot, cone, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply,
      map_mul, Polynomial.expand_X, Polynomial.expand_C]
    ring
  have h2 := congrArg (fun φ => φ F) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2, hF]
  simp only [map_pow, MvPolynomial.aeval_X, map_mul, Polynomial.expand_X, Polynomial.expand_C]
  ring

end OMA.P_mo_283398

theorem OMA.solution : type_of% @OMA.S_mo_283398.main := by
  intro F hF
  have he : exceptionalChart F = Polynomial.X := by
    rw [exceptionalChart, OMA.P_mo_283398.pivot_eq F hF]
    simp
  have hd : divisorChart F = Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X ^ 2 := by
    rw [divisorChart, OMA.P_mo_283398.pivot_eq F hF]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp
    ring
  have h1 : (exceptionalChart F).natTrailingDegree = 1 := by
    rw [he, Polynomial.natTrailingDegree_X]
  have h2 : (divisorChart F).natTrailingDegree = 2 := by
    rw [hd, Polynomial.natTrailingDegree_mul_X_pow, Polynomial.natTrailingDegree_C]
    simp [MvPolynomial.X_ne_zero]
  refine ⟨h2, h1, ?_⟩
  rw [h1, h2]
  norm_num
