import OMAStatements.S_mo_403541
-- Credit: @Oceanswave

/-!
The set of even-length words over a one-letter alphabet contains the empty word and is
closed under concatenation (since lengths add). Taking `u = [()]`, `n = [(), ()]`, and
`v = [()]` shows that `n` is nonempty and even, `u ++ n ++ v` has length `4` (hence is
even), while `u` has length `1` (hence is not even).
-/

theorem OMA.solution : type_of% @OMA.S_mo_403541.main := by
  refine ⟨rfl, fun u v hu hv => ?_, [()], [(), ()], [()], List.cons_ne_nil _ _, rfl, rfl, ?_⟩
  · dsimp only [OMA.S_mo_403541.evenWord] at hu hv ⊢
    rw [List.length_append]
    omega
  · intro h
    cases h
