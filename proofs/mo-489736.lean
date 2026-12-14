import OMAStatements.S_mo_489736
open Finset
-- Induct on the set of switched vertices with Finset.piecewise, so each step is one rewrite chain via the invariant line.
theorem OMA.solution : type_of% @OMA.S_mo_489736.main := by
  intro V E _ _ _ _ _ _ p j R I b n l A u
  have H x (s : Finset V) : A (s.piecewise x b) = A b * ∏ v ∈ s, I v (x v) / I v (b v) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s e ih =>
      obtain ⟨c,d⟩ := l v _ (u v (s.piecewise x b))
      rw [piecewise_insert, d, prod_insert e, mul_left_comm, ← ih, ← Function.update_eq_self v (s.piecewise x b), d, piecewise_eq_of_notMem _ _ _ e]
      field_simp [n v]
  obtain ⟨C, k⟩ : ∃ C, ∀ x, A x = C * ∏ v, I v (x v) := ⟨A b / ∏ v, I v (b v), fun x => by simpa [prod_div_distrib, div_mul_eq_mul_div, mul_div_assoc] using H x .univ⟩
  exact ⟨C, fun D => by simp only [k]⟩
