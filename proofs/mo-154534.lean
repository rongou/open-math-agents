import OMAStatements.S_mo_154534

open OMA.S_mo_154534 Matrix
open scoped NNReal Matrix

theorem OMA.solution : type_of% @OMA.S_mo_154534.main := by
  classical
  intro π P _ _ stat first rest
  let col (fs : List Density) :=
    (fs.map (fun f => P * diagonal f)).prod *ᵥ 1
  have marginal (fs : List Density) (i : State) :
      (∑ t, weight P i fs t) = col fs i := by
    induction fs generalizing i with
    | nil => fin_cases i <;> simp [weight, col]
    | cons f fs ih =>
      let split := Fin.consEquiv (fun _ : Fin (fs.length+1) => State)
      trans ∑ t : State × (Fin fs.length → State), weight P i (f :: fs) (split t)
      · exact (split.sum_comp _).symm
      rw [Fintype.sum_prod_type]
      change (∑ j, ∑ t, P i j * f j * weight P j fs t) = _
      simp_rw [← Finset.mul_sum, ih]
      change _ = (((P * diagonal f) * (fs.map (fun g => P * diagonal g)).prod) *ᵥ _) i
      rw [← Matrix.mulVec_mulVec]
      simp only [col, Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
  have eq : likelihood π P first rest = matrixValue π P (first :: rest) := by
    simp only [likelihood, marginal, matrixValue, List.map_cons, List.prod_cons,
      ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, stat]
    simp [dotProduct, col, Matrix.mulVec_diagonal, mul_assoc]
  exact ⟨eq, fun _ => by rw [eq]⟩
