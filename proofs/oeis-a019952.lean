import OMAStatements.S_oeis_a019952

open OMA.S_oeis_a019952

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019952.main) := by
  rintro ⟨a, b, _, _, ha, hb, _, _, _, _, _, _, _, _, _, hs, _⟩
  have h := hs 1 (by decide)
  rw [ha, hb] at h
  have hd : digit 1 < 10 := Nat.mod_lt _ (by decide)
  omega
