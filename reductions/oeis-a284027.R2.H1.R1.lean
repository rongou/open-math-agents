import OMAReductions.R_oeis_a284027_R2

/-! The phase-one support cell is eventually constantly on.  This reduction
isolates the first relevant generation from the tail invariant. -/

namespace OMA.R_oeis_a284027_R2_H1_R1

open OMA.S_oeis_a284027

def H1 : Prop := cell 782 25 2 1 = true

def H2 : Prop := ∀ t : ℕ, 26 ≤ t → cell 782 t 2 1 = true

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2.H1 := by
  intro base tail t ht hp
  by_cases h25 : t = 25
  · subst t
    exact base
  · exact tail t (by omega)

end OMA.R_oeis_a284027_R2_H1_R1
