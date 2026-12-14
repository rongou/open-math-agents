import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1
import Mathlib

-- Reduction oeis-a339624.R1.H2.R1.H1.R1.H1.R1 of step oeis-a339624.R1.H2.R1.H1.R1.H1
-- Credit: @MBimrose

/-!
Second-level split of the A339624 (Simmons) conjecture for bases `41..60`: the small exponents
are proved here, the large ones stay open.

The parent step `oeis-a339624.R1.H2.R1.H1.R1.H1` is
`∀ n k, 40 < n → n ≤ 60 → 5 ≤ k → ¬ Pal (n ^ k)`, where `Pal m` says the base-10 digit list of
`m` equals its reverse.

This file proves the window `5 ≤ k ≤ 44` itself: `window` is a kernel-checked certificate, one
goal `¬ Pal (n ^ k)` for each of the `20 * 40 = 800` pairs, closed by `interval_cases` on both
`n` and `k` followed by kernel `decide` (which computes the concrete power and its base-10 digit
list; no `native_decide`, no `norm_num` needed because the goal is a decidable equality of digit
lists, not an arithmetic identity). Nothing above `k = 44` is touched.

What remains is split into two bands, each a strict sub-case of the parent hypothesis:

* `H1`: `44 < k ≤ 1000`;
* `H2`: `1000 < k`.

`main` only performs the case distinctions, so nothing beyond the parent hypothesis is assumed.
-/

namespace OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a339624

/-- Kernel-checked certificate for exponents `5 ≤ k ≤ 44` on bases `41..60`: no `n ^ k` is a
base-10 palindrome. -/
private theorem window (n k : ℕ) (hn0 : 40 < n) (hn1 : n ≤ 60) (hk0 : 5 ≤ k) (hk1 : k ≤ 44) :
    ¬ Pal (n ^ k) := by
  interval_cases n <;> interval_cases k <;> (rw [Pal]; decide)

/-- First band of the remaining exponents: `44 < k ≤ 1000`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 40 < n → n ≤ 60 → 44 < k → k ≤ 1000 → ¬ Pal (n ^ k)

/-- Second band of the remaining exponents: `1000 < k`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 40 < n → n ≤ 60 → 1000 < k → ¬ Pal (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a339624_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k hn0 hn1 hk
  by_cases hsmall : k ≤ 44
  · exact window n k hn0 hn1 hk hsmall
  · by_cases hband : k ≤ 1000
    · exact h1 n k hn0 hn1 (by omega) hband
    · exact h2 n k hn0 hn1 (by omega)

end OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1
