import OMAStatements.S_mo_228811
import Mathlib

open OMA.S_mo_228811

theorem OMA.solution : type_of% @OMA.S_mo_228811.main := by
  intro α R _ _ _ π1 X
  refine ⟨?_, ?_⟩
  · unfold generalizedCycleIndex cycleIndexEval
    simp [Multiset.prod_replicate, numCycles]
    exact Fintype.sum_equiv (Equiv.mulRight π1) _ _ (fun π => rfl)
  · intro π2 c1 c2
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      simp only [factorMap, Subtype.mk.injEq, Prod.mk.injEq] at h
      exact Subtype.ext (mul_right_cancel h.1)
    · rintro ⟨⟨r1, r2⟩, h1, h2, h3⟩
      have e2 : r1 * π1⁻¹ * π2 = r2 := by
        rw [mul_assoc, ← h3]; group
      refine ⟨⟨r1 * π1⁻¹, ?_, ?_⟩, ?_⟩
      · simpa using h1
      · rw [e2]; exact h2
      · simp only [factorMap, Subtype.mk.injEq, Prod.mk.injEq]
        exact ⟨by group, e2⟩
