import OMAReductions.R_oeis_a081169_R1
import Mathlib

/-!
# A081169, step `oeis-a081169.R1.H2`: split by stopping time modulo `2^13`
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

namespace OMA.R_oeis_a081169_R1_H2_R1

open OMA.S_oeis_a081169

/-- Lifts with a uniform descent at modulus 8192. -/
def H1 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 49 ∨ y % 256 = 65 ∨ y % 256 = 89 ∨ y % 256 = 97 ∨ y % 256 = 101) →
    y % 8192 ∈ ([49, 89, 101, 345, 561, 601, 817, 1073, 1113, 1121, 1125, 1377, 1585, 1625, 1633, 1857, 1893, 2097, 2145, 2149, 2393, 2405, 2649, 2661, 2865, 2917, 3121, 3161, 3169, 3173, 3633, 3673, 3685, 3941, 4145, 4197, 4697, 4709, 5169, 5217, 5221, 5721, 5953, 5989, 6193, 6209, 6245, 6465, 6489, 6745, 6757, 6961, 6977, 7001, 7217, 7257, 7269, 7473, 7513, 7729, 7769, 7985, 8001] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ y : ℕ, y ∉ loopEntries → 2 ≤ y →
    (y % 256 = 49 ∨ y % 256 = 65 ∨ y % 256 = 89 ∨ y % 256 = 97 ∨ y % 256 = 101) →
    y % 8192 ∉ ([49, 89, 101, 345, 561, 601, 817, 1073, 1113, 1121, 1125, 1377, 1585, 1625, 1633, 1857, 1893, 2097, 2145, 2149, 2393, 2405, 2649, 2661, 2865, 2917, 3121, 3161, 3169, 3173, 3633, 3673, 3685, 3941, 4145, 4197, 4697, 4709, 5169, 5217, 5221, 5721, 5953, 5989, 6193, 6209, 6245, 6465, 6489, 6745, 6757, 6961, 6977, 7001, 7217, 7257, 7269, 7473, 7513, 7729, 7769, 7985, 8001] : List ℕ) →
    ∃ k : ℕ, (tmap^[k]) y < y

theorem main : H1 → H2 → OMA.R_oeis_a081169_R1.H2 := by
  intro h1' h2'
  intro y hyloop hy h256
  by_cases c : y % 8192 ∈ ([49, 89, 101, 345, 561, 601, 817, 1073, 1113, 1121, 1125, 1377, 1585, 1625, 1633, 1857, 1893, 2097, 2145, 2149, 2393, 2405, 2649, 2661, 2865, 2917, 3121, 3161, 3169, 3173, 3633, 3673, 3685, 3941, 4145, 4197, 4697, 4709, 5169, 5217, 5221, 5721, 5953, 5989, 6193, 6209, 6245, 6465, 6489, 6745, 6757, 6961, 6977, 7001, 7217, 7257, 7269, 7473, 7513, 7729, 7769, 7985, 8001] : List ℕ)
  · exact h1' y hyloop hy h256 c
  · exact h2' y hyloop hy h256 c

end OMA.R_oeis_a081169_R1_H2_R1
