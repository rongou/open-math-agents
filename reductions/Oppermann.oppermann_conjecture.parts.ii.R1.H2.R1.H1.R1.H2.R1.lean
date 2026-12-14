import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Oppermann.oppermann_conjecture.parts.ii.R1.H2.R1.H1.R1.H2.R1 of step Oppermann.oppermann_conjecture.parts.ii.R1.H2.R1.H1.R1.H2
-- Credit: @dreadloop
/-!
# Oppermann, step `Oppermann.oppermann_conjecture.parts.ii.R1.H2.R1.H1.R1.H2`: split at `x = 10000`

* `H1`: `2500 < x ≤ 10000` (finite range: a prime `x ^ 2 + d` with small `d` can be
  certified coprime to `10000 !`, the same certificate style as the proved step up to 2500);
* `H2`: `10000 < x ≤ 70500000000000` (the remaining range).
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1

open Finset

/-- The finite range up to `10 ^ 4`. -/
def H1 : Prop :=
  ∀ x : ℕ, 1000 < x → x ≤ 10000 → 2500 < x →
    ∃ p ∈ Ioo (x ^ 2) (x * (x + 1)), p.Prime

/-- The remaining range. -/
def H2 : Prop :=
  ∀ x : ℕ, 10000 < x → x ≤ 70500000000000 →
    ∃ p ∈ Ioo (x ^ 2) (x * (x + 1)), p.Prime

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 x c0 c1 c2
  by_cases h : x ≤ 10000
  · exact h1 x c0 h c2
  · exact h2 x (by omega) c1

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1
