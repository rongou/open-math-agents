import OMAStatements.S_oeis_a147638

namespace OEISA147638Disproof

open OMA.S_oeis_a147638

/-- The seventh listed triple is `(1701, 1701, 1048576)`. It is not `valid`, since
`a < b` fails (and `a + b ≠ c`), so it cannot be a record. -/
theorem main_disproof :
    ¬ (∀ i : Fin 7, IsRecord aValues[i.val]! bValues[i.val]! cValues[i.val]!) := by
  intro h
  have hlt : aValues[(6 : Fin 7).val]! < bValues[(6 : Fin 7).val]! := (h 6).1.2.2.1
  exact absurd hlt (by decide)

end OEISA147638Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147638.main) := OEISA147638Disproof.main_disproof
