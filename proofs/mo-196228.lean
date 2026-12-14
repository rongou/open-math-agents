import OMAStatements.S_mo_196228
import Mathlib

open OMA.S_mo_196228

theorem OMA.solution : type_of% @OMA.S_mo_196228.main := by
  intro V _ _ L n i f f' hf hf' x y hx hy
  have s : sign n * sign n = 1 := by unfold sign; split <;> norm_num
  constructor
  · exact ⟨f.graded i x hx.1, by simpa [S_mo_196228.comm, hx.2] using hf x⟩
  · rintro ⟨t, ht⟩ ⟨z, hz, he⟩
    refine ⟨t.op x + sign n • f'.op z, ?_, ?_⟩
    · apply Submodule.add_mem
      · convert t.graded i x hx.1 using 2 <;> ring
      · apply Submodule.smul_mem
        convert f'.graded (i+1) z hz using 2 <;> ring
    · have h1 : f.op x - f'.op x = L.d (t.op x) := by simpa [S_mo_196228.comm, hx.2] using ht x
      have h2 := sub_eq_zero.mp (hf' z)
      rw [map_add, map_smul, h2, smul_smul, s, one_smul, ← he, map_sub, ← h1]
      abel

