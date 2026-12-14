import OMAReductions.R_oeis_a003075_R2

-- Reduction oeis-a003075.R2.H2.R1 of step oeis-a003075.R2.H2
-- Credit: @mt-art

/-!
# One construction per wire count for A003075

`OMA.R_oeis_a003075_R2.H2` is the construction side of `minSize 13 = 45`,
`minSize 14 = 51`, `minSize 15 = 56`, `minSize 16 = 60`: four separate inequalities
`minSize n ≤ s`. Each one is witnessed by its own explicit sorting network, a finite object
checked by the zero-one principle, and none of the four is needed for the others. Splitting them
keeps each witness small enough to be checked on its own.
-/

namespace OMA.R_oeis_a003075_R2_H2_R1

open OMA.S_oeis_a003075

/-- A sorting network on 13 wires with 45 comparators. -/
def H1 : Prop := minSize 13 ≤ 45

/-- A sorting network on 14 wires with 51 comparators. -/
def H2 : Prop := minSize 14 ≤ 51

/-- A sorting network on 15 wires with 56 comparators. -/
def H3 : Prop := minSize 15 ≤ 56

/-- A sorting network on 16 wires with 60 comparators. -/
def H4 : Prop := minSize 16 ≤ 60

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a003075_R2.H2 :=
  fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a003075_R2_H2_R1
