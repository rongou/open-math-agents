import OMAStatements.S_mo_273643
import Mathlib

-- Problem: mo-273643, rows with at most d ones each leave at least N - |rows| d all-zero columns
-- Upstream: formal-conjectures statements/mo-273643.lean:0 (declaration OMA.S_mo_273643.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  classical
  refine ⟨Finset.univ \ (rows.biUnion fun i =>
    (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)), ?_, ?_⟩
  · have h1 : (rows.biUnion fun i =>
        (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)).card ≤ rows.card * d :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => hA i)
    rw [Finset.card_univ_diff, Fintype.card_fin]
    omega
  · intro i hi j hj
    have hj' := (Finset.mem_sdiff.mp hj).2
    by_contra h
    apply hj'
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩⟩
