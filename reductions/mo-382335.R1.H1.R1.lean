import OMAReductions.R_mo_382335_R1

-- Reduction mo-382335.R1.H1.R1 of step mo-382335.R1.H1
-- Credit: @charlesbreeze

namespace OMA.R_mo_382335_R1_H1_R1

open OMA.S_mo_382335

def H1 : Prop := ∀ x0 x1 x2 : Int,
  spinorIG 3 (completeEdges 3) (vec3 x0 x1 x2) =
    4 * (x0 - x1) * (x0 - x2) * (x1 - x2)

def H2 : Prop := ∀ x0 x1 x2 : Int,
  spinorIG 3 [(0, 1), (0, 2)] (vec3 x0 x1 x2) =
    2 * (x0 - x1) * (x0 - x2)

def H3 : Prop := ∀ x0 x1 x2 x3 : Int,
  spinorIG 4 (completeEdges 4) (vec4 x0 x1 x2 x3) =
    144 * (x0 - x1) * (x0 - x2) * (x0 - x3) * (x1 - x2) * (x1 - x3) * (x2 - x3)

def H4 : Prop := ∀ x0 x1 x2 x3 : Int,
  spinorIG 4 [(0, 2), (0, 3), (1, 2), (1, 3)] (vec4 x0 x1 x2 x3) =
    16 * x0 ^ 2 * x1 ^ 2 - 16 * x0 ^ 2 * x1 * x2 - 16 * x0 ^ 2 * x1 * x3 +
    2 * x0 ^ 2 * x2 ^ 2 + 12 * x0 ^ 2 * x2 * x3 + 2 * x0 ^ 2 * x3 ^ 2 -
    16 * x0 * x1 ^ 2 * x2 - 16 * x0 * x1 ^ 2 * x3 + 12 * x0 * x1 * x2 ^ 2 +
    40 * x0 * x1 * x2 * x3 + 12 * x0 * x1 * x3 ^ 2 - 16 * x0 * x2 ^ 2 * x3 -
    16 * x0 * x2 * x3 ^ 2 + 2 * x1 ^ 2 * x2 ^ 2 + 12 * x1 ^ 2 * x2 * x3 +
    2 * x1 ^ 2 * x3 ^ 2 - 16 * x1 * x2 ^ 2 * x3 - 16 * x1 * x2 * x3 ^ 2 +
    16 * x2 ^ 2 * x3 ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_382335_R1.H1 := by
  intro k3 star k4 grid
  constructor
  · intro x0 x1 x2
    exact ⟨k3 x0 x1 x2, star x0 x1 x2⟩
  · intro x0 x1 x2 x3
    exact ⟨k4 x0 x1 x2 x3, grid x0 x1 x2 x3⟩

end OMA.R_mo_382335_R1_H1_R1
