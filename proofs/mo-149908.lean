import OMAStatements.S_mo_149908
import Mathlib
open OMA.S_mo_149908
theorem OMA.solution : type_of% @OMA.S_mo_149908.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d z
    exact ⟨(⟨z.1.val - d, by omega⟩, ⟨z.2.val - d, by omega⟩), (⟨min z.1.val d, by omega⟩, ⟨min z.2.val d, by omega⟩), by simp, by simp⟩
  · intro d z
    let j := min d (z.val / 4)
    refine ⟨⟨z.val - 4*j, ?_⟩, (⟨j, ?_⟩, ⟨j, ?_⟩), ?_⟩ <;> simp only [res, j] <;> omega
  · intro h
    obtain ⟨⟨a,b⟩, e⟩ := h (⟨2, by decide⟩ : CMon 1)
    have := congrArg Fin.val e
    change a.val + 3*b.val = 2 at this
    omega
