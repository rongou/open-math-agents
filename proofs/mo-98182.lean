import OMAStatements.S_mo_98182

-- Each round that changes the relation drops its size by one, so round m*n+1 equals round m*n;
-- every simulation lies in every round by induction.

open OMA.S_mo_98182

theorem OMA.solution : type_of% @OMA.S_mo_98182.main := by
  intro m n l r c
  let f := rounds l r c
  have s k : f (k+1) ⊆ f k := Finset.filter_subset _ _
  have h k : f (k+1) ≠ f k → (f (k+1)).card + k < m*n := by
    induction k <;> intro e <;> have := Finset.card_lt_card ((s _).ssubset_of_ne e)
    · simpa [f, rounds]
    · have := ‹_ ≠ _ → _› fun h => e (congrArg (prune l r c) h); omega
  refine ⟨fun a b hab => (Finset.mem_filter.1 ((not_not.1 <| (h (m*n)).mt (by omega)).superset hab)).2, fun S hS => ?_⟩
  induction m*n with
  | zero => exact Finset.subset_univ _
  | succ k ih => exact fun x hx => Finset.mem_filter.2 ⟨ih hx, (hS _ _ hx).imp_right fun h c hc => (h c hc).imp fun d h => ⟨h.1, ih h.2⟩⟩
