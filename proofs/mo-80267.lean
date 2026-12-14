import OMAStatements.S_mo_80267

open OMA.S_mo_80267

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/mo-80267.lean#L5-L22 (via LTS Wiki)
-- We keep the two strategies on [1, 4] and certify the lower bound directly on that interval.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80267.main) := by
  have best (u : Strategy) (v : Valid 1 4 u) (c : cost u = 4) : IsOptimal 4 u := by
    refine ⟨v, fun w hw => ?_⟩
    rw [c]
    cases w with
    | leaf => contradiction
    | guess p l r =>
      cases r <;> (try rename_i q x y; cases y) <;> cases l <;>
        simp_all [Valid, cost] <;> omega
  let s := Strategy.guess 1 .leaf (.guess 3 .leaf .leaf)
  let t := Strategy.guess 3 (.guess 1 .leaf .leaf) .leaf
  intro h
  exact (by decide : some 1 ≠ some 3) (h 4 s t (best s (by simp [s, Valid]) rfl)
    (best t (by simp [t, Valid]) rfl))
