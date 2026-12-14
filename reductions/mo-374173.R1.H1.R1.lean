import OMAReductions.R_mo_374173_R1
import Mathlib

-- Reduction mo-374173.R1.H1.R1 of step mo-374173.R1.H1.
-- Credit: @YevhenDiachenko0
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# The digit-count case of the first-power sieve, and what is left

This file does not prove the step. Write `k = ∑ k_i p^i` in base `p` (digits `k_i < p`,
positions `i < 1 + log_p k`). By Lucas' theorem `C(n, k) ≡ ∏ C(n_i, k_i) (mod p)` for
`n < p ^ (1 + log_p k)`. The product is `0` unless `n_i ≥ k_i` at every position, and then it
only depends on the digits `n_i` at the positions with `k_i > 0`; there are
`∏_{k_i > 0} (p - k_i)` such digit choices. So when this weight is at most `p - 2`, at most
`p - 1` residues are hit and one residue `r < p` is missed. (This criterion appears in the
MathOverflow answer to question 374173.)

* `H1` is that digit-count case: for a prime `p ≤ k` with weight `≤ p - 2`, some residue
  `r < p` is missed by every `C(n, k)` with `n < p ^ (1 + log_p k)`. A Lean proof of `H1`
  exists (Lucas' theorem `Choose.choose_modEq_prod_range_choose_nat` and a box count).
  It covers, for instance, `k + 1 = c p` with `3 ≤ c ≤ p` and `k = c p` with `2 ≤ c < p`.
* `H2` is the rest, and it is open: every `k` outside the two lists of the step such that every
  prime `p ≤ k` has weight `≥ p - 1`. This case is not empty: `k = 12` has weight `9` at `p = 5`
  (digits `2, 2`) and weight `≥ p - 1` at `2, 3, 7, 11`, yet `p = 5` misses the residue `2`
  (the digit-product set is `{0, 1, 3, 4}`). Among `k ≤ 10^5`, 8458 values (17 of them the
  listed ones) are not covered by `H1`; a computer check of the exact digit-product sets finds
  a missed residue at some prime for every `k ≤ 2 · 10^6` outside the two lists (computer
  observations, not part of this file).

`main` is the case distinction.
-/

namespace OMA.R_mo_374173_R1_H1_R1

open Finset

/-- The digit-count case: a prime `p ≤ k` with `∏_{k_i > 0} (p - k_i) ≤ p - 2` misses a
residue. -/
def H1 : Prop :=
  ∀ k p : ℕ, p.Prime → p ≤ k →
    (∏ i ∈ range (1 + Nat.log p k),
      (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2 ≤ p →
    ∃ r : ℕ, r < p ∧ ∀ n < p ^ (1 + Nat.log p k), ¬ Nat.ModEq p (n.choose k) r

/-- The rest: indices outside the two lists at which every prime `p ≤ k` has digit-count
weight at least `p - 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k →
    k ∉ ({1, 2, 3, 4, 5, 9, 11, 17, 29} : Finset ℕ) →
    k ∉ ({7, 13, 25, 59, 61, 71, 191, 193} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p < (∏ i ∈ range (1 + Nat.log p k),
        (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2) →
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ∧
      ∀ n < p ^ (1 + Nat.log p k), ¬ Nat.ModEq p (n.choose k) r

theorem main : H1 → H2 → OMA.R_mo_374173_R1.H1 := by
  intro h1 h2 k hk hu hex
  by_cases hc : ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ (∏ i ∈ range (1 + Nat.log p k),
      (if k / p ^ i % p = 0 then 1 else p - k / p ^ i % p)) + 2 ≤ p
  · obtain ⟨p, hp, hpk, hw⟩ := hc
    obtain ⟨r, hr, hmiss⟩ := h1 k p hp hpk hw
    exact ⟨p, r, hp, hpk, hr, hmiss⟩
  · refine h2 k hk hu hex (fun p hp hpk => ?_)
    by_contra hge
    exact hc ⟨p, hp, hpk, by omega⟩

end OMA.R_mo_374173_R1_H1_R1
