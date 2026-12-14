import OMAStatements.S_oeis_a365440

open OMA.S_oeis_a365440

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365440.main) := by
  intro h
  have hc : inColumn 3 1 := by
    refine ⟨{(0, 2), (1, 2)}, {(2, 0), (2, 1)}, ?_⟩
    unfold twoParts connected separated widthOne
    decide +kernel
  have hd := (h.1 1 3 (by decide) (by decide)).mp hc 0
  have hn : difference 3 0 ≠ (expected 1)[0]?.getD 0 := by
    decide +kernel
  exact hn hd
