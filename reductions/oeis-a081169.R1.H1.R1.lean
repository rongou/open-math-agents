import OMAReductions.R_oeis_a081169_R1
import Mathlib

/-!
# A081169, step `oeis-a081169.R1.H1`: split by stopping time modulo `2^13`
Write `y = 2^s q + r`. For `s` halvings the parity of every iterate is fixed by `r`, so the iterate
after them is `3^a q + c` with constants depending only on `r`; when `3^a < 2^s` and `c < r` it is
below `y` for every `q` (the class has stopping time at most `s`). The map is `y/2` when even and
`3y - 1` when odd, as in reductions/oeis-a081169.R1.lean and the statement of A081169.

* `H1`: the 58 lifts modulo `8192` of the step's classes with a uniform descent
  (finite symbolic certificates);
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @EtienneLefranc
-- Checker retrigger: no check-proof run was queued on the original opening.

namespace OMA.R_oeis_a081169_R1_H1_R1

open OMA.S_oeis_a081169

/-- Lifts with a uniform descent at modulus 8192. -/
def H1 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 1 ∨ y % 256 = 5 ∨ y % 256 = 17 ∨ y % 256 = 25 ∨ y % 256 = 33) →
    y % 8192 ∈ ([25, 33, 281, 289, 517, 537, 793, 801, 1049, 1313, 1541, 1561, 1817, 2065, 2073, 2309, 2321, 2337, 2565, 2577, 2585, 2821, 3077, 3089, 3097, 3333, 3361, 3589, 3865, 4101, 4113, 4121, 4129, 4357, 4385, 4613, 4633, 4641, 4897, 5125, 5145, 5153, 5409, 5637, 5921, 6161, 6169, 6177, 6405, 6433, 6661, 6945, 7173, 7193, 7457, 7685, 7937, 7961] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 1 ∨ y % 256 = 5 ∨ y % 256 = 17 ∨ y % 256 = 25 ∨ y % 256 = 33) →
    y % 8192 ∉ ([25, 33, 281, 289, 517, 537, 793, 801, 1049, 1313, 1541, 1561, 1817, 2065, 2073, 2309, 2321, 2337, 2565, 2577, 2585, 2821, 3077, 3089, 3097, 3333, 3361, 3589, 3865, 4101, 4113, 4121, 4129, 4357, 4385, 4613, 4633, 4641, 4897, 5125, 5145, 5153, 5409, 5637, 5921, 6161, 6169, 6177, 6405, 6433, 6661, 6945, 7173, 7193, 7457, 7685, 7937, 7961] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

theorem main : H1 → H2 → OMA.R_oeis_a081169_R1.H1 := by
  intro h1' h2'
  intro y hyloop hy h256
  by_cases c : y % 8192 ∈ ([25, 33, 281, 289, 517, 537, 793, 801, 1049, 1313, 1541, 1561, 1817, 2065, 2073, 2309, 2321, 2337, 2565, 2577, 2585, 2821, 3077, 3089, 3097, 3333, 3361, 3589, 3865, 4101, 4113, 4121, 4129, 4357, 4385, 4613, 4633, 4641, 4897, 5125, 5145, 5153, 5409, 5637, 5921, 6161, 6169, 6177, 6405, 6433, 6661, 6945, 7173, 7193, 7457, 7685, 7937, 7961] : List ℕ)
  · exact h1' y hyloop hy h256 c
  · exact h2' y hyloop hy h256 c

end OMA.R_oeis_a081169_R1_H1_R1
