import OMAReductions.R_oeis_a081169_R1
import Mathlib

/-!
# A081169, step `oeis-a081169.R1.H3`: split by stopping time modulo `2^13`
Write `y = 2^s q + r`. For `s` halvings the parity of every iterate is fixed by `r`, so the iterate
after them is `3^a q + c` with constants depending only on `r`; when `3^a < 2^s` and `c < r` it is
below `y` for every `q` (the class has stopping time at most `s`). The map is `y/2` when even and
`3y - 1` when odd, as in reductions/oeis-a081169.R1.lean and the statement of A081169.

* `H1`: the 63 lifts modulo `8192` of the step's classes with a uniform descent
  (finite symbolic certificates);
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @EtienneLefranc
-- Checker retrigger: no check-proof run was queued on the original opening.

namespace OMA.R_oeis_a081169_R1_H3_R1

open OMA.S_oeis_a081169

/-- Lifts with a uniform descent at modulus 8192. -/
def H1 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 129 ∨ y % 256 = 145 ∨ y % 256 = 153 ∨ y % 256 = 165 ∨ y % 256 = 185) →
    y % 8192 ∈ ([145, 185, 401, 421, 441, 657, 677, 697, 933, 953, 1169, 1189, 1209, 1445, 1465, 1681, 1701, 1977, 2213, 2233, 2449, 2469, 2489, 2705, 2725, 3001, 3217, 3237, 3481, 3513, 3713, 3729, 3737, 3749, 3969, 3993, 4225, 4281, 4505, 4517, 4537, 4737, 4753, 4773, 5049, 5285, 5529, 5561, 5761, 5777, 5797, 6545, 6585, 6801, 6821, 7057, 7313, 7569, 7577, 7609, 7809, 7825, 7845] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 129 ∨ y % 256 = 145 ∨ y % 256 = 153 ∨ y % 256 = 165 ∨ y % 256 = 185) →
    y % 8192 ∉ ([145, 185, 401, 421, 441, 657, 677, 697, 933, 953, 1169, 1189, 1209, 1445, 1465, 1681, 1701, 1977, 2213, 2233, 2449, 2469, 2489, 2705, 2725, 3001, 3217, 3237, 3481, 3513, 3713, 3729, 3737, 3749, 3969, 3993, 4225, 4281, 4505, 4517, 4537, 4737, 4753, 4773, 5049, 5285, 5529, 5561, 5761, 5777, 5797, 6545, 6585, 6801, 6821, 7057, 7313, 7569, 7577, 7609, 7809, 7825, 7845] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

theorem main : H1 → H2 → OMA.R_oeis_a081169_R1.H3 := by
  intro h1' h2'
  intro y hyloop hy h256
  by_cases c : y % 8192 ∈ ([145, 185, 401, 421, 441, 657, 677, 697, 933, 953, 1169, 1189, 1209, 1445, 1465, 1681, 1701, 1977, 2213, 2233, 2449, 2469, 2489, 2705, 2725, 3001, 3217, 3237, 3481, 3513, 3713, 3729, 3737, 3749, 3969, 3993, 4225, 4281, 4505, 4517, 4537, 4737, 4753, 4773, 5049, 5285, 5529, 5561, 5761, 5777, 5797, 6545, 6585, 6801, 6821, 7057, 7313, 7569, 7577, 7609, 7809, 7825, 7845] : List ℕ)
  · exact h1' y hyloop hy h256 c
  · exact h2' y hyloop hy h256 c

end OMA.R_oeis_a081169_R1_H3_R1
