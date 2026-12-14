import OMAStatements.S_arxiv_2609_20422
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM h1 h2
  obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := M) (t := Finset.Icc 1 k) (by simp; omega)
  rw [Finset.mem_Icc] at hj
  apply Finset.card_le_card_of_injOn (fun i => if i < j then i else i - 1)
  · intro i hi
    have hik := Finset.mem_Icc.mp (hM hi)
    have hij : i ≠ j := fun h => hjM (h ▸ hi)
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Icc]
    refine ⟨⟨i, hi, ?_⟩, ?_⟩ <;> split_ifs <;> omega
  · intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp (hM ha)
    have hb' := Finset.mem_Icc.mp (hM hb)
    have haj : a ≠ j := fun h => hjM (h ▸ ha)
    have hbj : b ≠ j := fun h => hjM (h ▸ hb)
    simp only at hab
    split_ifs at hab <;> omega
