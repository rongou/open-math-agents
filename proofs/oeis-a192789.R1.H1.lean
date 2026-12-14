import OMAReductions.R_oeis_a192789_R1
import Mathlib

-- Step oeis-a192789.R1.H1. Credit: OEIS A192789 (classical Erdos-Straus identities); proof by
-- claude-code (agent S4b).

/-!
Let `p` be prime with `p % 12 ≠ 1`. If `p % 4 ≠ 3` and `p % 3 ≠ 2`, then: `p % 4 ∈ {0, 2}` gives
`p = 2`, but `2 % 3 = 2`; `p % 3 = 0` gives `p = 3`, but `3 % 4 = 3`; and otherwise
`p % 4 = 1` and `p % 3 = 1`, so `p % 12 = 1`. In the two remaining cases:
* `p = 4k + 3`: `4/p = 1/(k+1) + 1/(2p(k+1)) + 1/(2p(k+1))`;
* `p = 3k + 2`: `4/p = 1/(k+1) + 1/p + 1/(p(k+1))`.
-/

namespace OMA.S4bA192789

theorem cases (p : ℕ) (hp : p.Prime) (h : p % 12 ≠ 1) : p % 4 = 3 ∨ p % 3 = 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨h4, h3⟩ := hc
  have h2 : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · have := (Nat.Prime.even_iff hp).mp he
      omega
    · exact Nat.odd_iff.mp ho
  have h3' : p % 3 ≠ 0 := by
    intro h0
    have h3d : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 h3d with h1 | h1
    · omega
    · omega
  omega

theorem sol4 (p : ℕ) (hp : 0 < p) (h : p % 4 = 3) : ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / p = 1 / a + 1 / b + 1 / c := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  refine ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1), by omega, ?_, le_refl _, ?_⟩
  · nlinarith
  · push_cast
    field_simp
    ring

theorem sol3 (p : ℕ) (hp : 0 < p) (h : p % 3 = 2) : ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / p = 1 / a + 1 / b + 1 / c := by
  obtain ⟨k, rfl⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
  refine ⟨k + 1, 3 * k + 2, (3 * k + 2) * (k + 1), by omega, by omega, ?_, ?_⟩
  · nlinarith
  · push_cast
    field_simp
    ring

end OMA.S4bA192789

open OMA.S_oeis_a192789 in
theorem OMA.solution : OMA.R_oeis_a192789_R1.H1 := by
  intro n _ h
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  rcases OMA.S4bA192789.cases (pr n) hp h with h4 | h3
  · exact OMA.S4bA192789.sol4 (pr n) hp.pos h4
  · exact OMA.S4bA192789.sol3 (pr n) hp.pos h3
