import OMAStatements.S_mo_382834
open OMA.S_mo_382834 Finset
-- No proper trap iff every point is reachable; then one simp with the powerset alternating sum closes main.
theorem E {d} (s t : P d) : traps s t = ∅ ↔ ∀ i, reaches s t i := by
  classical
  refine ⟨fun hn => ?_, fun h => eq_empty_of_forall_notMem fun A hA => ?_⟩
  · by_contra! h
    apply notMem_empty (univ.filter (reaches s t))
    rw [← hn]
    simp [traps, h]
    exact ⟨.refl, fun j hj => ⟨hj.tail (.inl rfl), hj.tail (.inr rfl)⟩⟩
  · simp [traps] at hA
    exact hA.2.1 (eq_univ_of_forall fun i => (h i).rec hA.1 fun _ _ _ => by aesop)

theorem OMA.solution : type_of% @OMA.S_mo_382834.main := by
  classical
  simp [sum_powerset_neg_one_pow_card, E]
