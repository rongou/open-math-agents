import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# WrapSlide 6×6 puzzle group is the full symmetric group

Source: https://mathoverflow.net/questions/185090 (comment on the question:
"At least for 6x6 and 8x8 (I suspect for all but did not test) the group is the full symmetric
group, so any permutation would be possible.")

In the 6×6 WrapSlide puzzle, the 36 tiles occupy cells `(r, c) : Fin 6 × Fin 6`. A basic move
slides one half of the board (top 3 rows `r < 3`, bottom 3 rows `3 ≤ r`, left 3 columns `c < 3`,
or right 3 columns `3 ≤ c`) by 1 unit with wrap-around (arithmetic in `Fin 6`); every slide by
1 to 5 units is a power of the corresponding unit slide `moveT`, `moveB`, `moveL`, or `moveR`
in `Equiv.Perm (Fin 6 × Fin 6)`. The claim stated here is that these four moves generate the full
symmetric group `⊤ : Subgroup (Equiv.Perm (Fin 6 × Fin 6))`.

Credit: @yhay81

Not stated here: God's number for WrapSlide (the main question), the 8×8 case, or general grid
sizes.
-/

namespace OMA.S_mo_185090

/-- Slide the top half (`r < 3`) right by 1 unit with wrap-around. -/
def moveT : Equiv.Perm (Fin 6 × Fin 6) where
  toFun p := if p.1.val < 3 then (p.1, p.2 + 1) else p
  invFun p := if p.1.val < 3 then (p.1, p.2 - 1) else p
  left_inv p := by dsimp; split_ifs <;> simp
  right_inv p := by dsimp; split_ifs <;> simp

/-- Slide the bottom half (`3 ≤ r`) right by 1 unit with wrap-around. -/
def moveB : Equiv.Perm (Fin 6 × Fin 6) where
  toFun p := if 3 ≤ p.1.val then (p.1, p.2 + 1) else p
  invFun p := if 3 ≤ p.1.val then (p.1, p.2 - 1) else p
  left_inv p := by dsimp; split_ifs <;> simp
  right_inv p := by dsimp; split_ifs <;> simp

/-- Slide the left half (`c < 3`) down by 1 unit with wrap-around. -/
def moveL : Equiv.Perm (Fin 6 × Fin 6) where
  toFun p := if p.2.val < 3 then (p.1 + 1, p.2) else p
  invFun p := if p.2.val < 3 then (p.1 - 1, p.2) else p
  left_inv p := by dsimp; split_ifs <;> simp
  right_inv p := by dsimp; split_ifs <;> simp

/-- Slide the right half (`3 ≤ c`) down by 1 unit with wrap-around. -/
def moveR : Equiv.Perm (Fin 6 × Fin 6) where
  toFun p := if 3 ≤ p.2.val then (p.1 + 1, p.2) else p
  invFun p := if 3 ≤ p.2.val then (p.1 - 1, p.2) else p
  left_inv p := by dsimp; split_ifs <;> simp
  right_inv p := by dsimp; split_ifs <;> simp

/-- The four basic 6×6 WrapSlide moves generate the full symmetric group on the 36 tiles. -/
theorem main :
    Subgroup.closure ({moveT, moveB, moveL, moveR} : Set (Equiv.Perm (Fin 6 × Fin 6))) = ⊤ := by
  sorry

end OMA.S_mo_185090
