import OMAStatements.S_mo_427816

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K _ _ p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨Q, rfl⟩ := hq
    exact ⟨P+Q, derivative_add⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / (n+1 : K)), ?_⟩
    rw [derivative_monomial_succ]
    congr 1
    field_simp
