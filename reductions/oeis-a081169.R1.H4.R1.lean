import OMAReductions.R_oeis_a081169_R1
import Mathlib

/-!
# A081169, step `oeis-a081169.R1.H4`: split by stopping time modulo `2^13`
Write `y = 2^s q + r`. For `s` halvings the parity of every iterate is fixed by `r`, so the iterate
after them is `3^a q + c` with constants depending only on `r`; when `3^a < 2^s` and `c < r` it is
below `y` for every `q` (the class has stopping time at most `s`). The map is `y/2` when even and
`3y - 1` when odd, as in reductions/oeis-a081169.R1.lean and the statement of A081169.

* `H1`: the 57 lifts modulo `8192` of the step's classes with a uniform descent
  (finite symbolic certificates);
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @EtienneLefranc
-- Checker retrigger: no check-proof run was queued on the original opening.

namespace OMA.R_oeis_a081169_R1_H4_R1

open OMA.S_oeis_a081169

/-- Lifts with a uniform descent at modulus 8192. -/
def H1 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 193 ∨ y % 256 = 209 ∨ y % 256 = 225 ∨ y % 256 = 229) →
    y % 8192 ∈ ([209, 225, 449, 737, 977, 1233, 1473, 1505, 1509, 1745, 1761, 2241, 2257, 2273, 2497, 2753, 2785, 3009, 3265, 3281, 3521, 3809, 4033, 4289, 4305, 4545, 4833, 5057, 5073, 5329, 5569, 5585, 5601, 5605, 5841, 5857, 5861, 6097, 6113, 6117, 6337, 6353, 6369, 6593, 6625, 6629, 6865, 6881, 7105, 7121, 7377, 7393, 7617, 7649, 7653, 7889, 7905] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 193 ∨ y % 256 = 209 ∨ y % 256 = 225 ∨ y % 256 = 229) →
    y % 8192 ∉ ([209, 225, 449, 737, 977, 1233, 1473, 1505, 1509, 1745, 1761, 2241, 2257, 2273, 2497, 2753, 2785, 3009, 3265, 3281, 3521, 3809, 4033, 4289, 4305, 4545, 4833, 5057, 5073, 5329, 5569, 5585, 5601, 5605, 5841, 5857, 5861, 6097, 6113, 6117, 6337, 6353, 6369, 6593, 6625, 6629, 6865, 6881, 7105, 7121, 7377, 7393, 7617, 7649, 7653, 7889, 7905] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

theorem main : H1 → H2 → OMA.R_oeis_a081169_R1.H4 := by
  intro h1' h2'
  intro y hyloop hy h256
  by_cases c : y % 8192 ∈ ([209, 225, 449, 737, 977, 1233, 1473, 1505, 1509, 1745, 1761, 2241, 2257, 2273, 2497, 2753, 2785, 3009, 3265, 3281, 3521, 3809, 4033, 4289, 4305, 4545, 4833, 5057, 5073, 5329, 5569, 5585, 5601, 5605, 5841, 5857, 5861, 6097, 6113, 6117, 6337, 6353, 6369, 6593, 6625, 6629, 6865, 6881, 7105, 7121, 7377, 7393, 7617, 7649, 7653, 7889, 7905] : List ℕ)
  · exact h1' y hyloop hy h256 c
  · exact h2' y hyloop hy h256 c

end OMA.R_oeis_a081169_R1_H4_R1
