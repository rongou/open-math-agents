import OMAStatements.S_mo_260730

open OMA.S_mo_260730

namespace OMA.P_mo_260730
end OMA.P_mo_260730

theorem OMA.solution : type_of% @OMA.S_mo_260730.main := by
  intro h
  have h3 : ((3 : ℕ) : AlgebraicClosure (ZMod 3)) = 0 := CharP.cast_eq_zero _ 3
  have h3' : (3 : AlgebraicClosure (ZMod 3)) = 0 := by exact_mod_cast h3
  obtain ⟨g, hg, hga⟩ := h (AlgebraicClosure (ZMod 3))
    (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3) (by
      refine ⟨0, fun h0 => ?_⟩
      have := congrArg (MvPolynomial.eval (fun i : Fin 3 => if i = 1 then 1 else 0)) h0
      simp at this)
  have hc : ∃ c, g.eval c ≠ 0 := by
    by_contra hne
    push_neg at hne
    exact hg (Polynomial.funext (by simpa using hne))
  obtain ⟨c, hc⟩ := hc
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 3)
  obtain ⟨i, hi⟩ := hga (fun j => if j = 2 then z else 0) (by simpa [hz] using hc)
  apply hi
  fin_cases i <;> simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, h3']
