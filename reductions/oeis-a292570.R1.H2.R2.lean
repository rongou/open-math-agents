import OMAReductions.R_oeis_a292570_R1
import Mathlib

/-!
Reduction of step oeis-a292570.R1.H2 by the number of distinct digits among the ten low decimal
digits of `N` (leading zeros of the low block included). This is the classification used by the
order-free pinned-copy construction: for a fixed multiset of low digits, a fixed table of designs
handles every arrangement, and the tables for different digit counts are disjoint.
-/

namespace OMA.R_oeis_a292570_R1_H2_R2

open OMA.S_oeis_a292570

-- At most four distinct digits among the ten low digits.
def H1 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card ≤ 4 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Exactly five distinct digits among the ten low digits.
def H2 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 5 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Exactly six distinct digits among the ten low digits.
def H3 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 6 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- At least seven distinct digits among the ten low digits.
def H4 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    7 ≤ ((Finset.range 10).image (fun i => N / 10^i % 10)).card →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a292570_R1.H2 := by
  intro h1 h2 h3 h4 N hlo hhi hp
  rcases Nat.lt_or_ge ((Finset.range 10).image (fun i => N / 10^i % 10)).card 5 with h | h
  · exact h1 N hlo hhi hp (by omega)
  · rcases Nat.lt_or_ge ((Finset.range 10).image (fun i => N / 10^i % 10)).card 6 with h' | h'
    · exact h2 N hlo hhi hp (by omega)
    · rcases Nat.lt_or_ge ((Finset.range 10).image (fun i => N / 10^i % 10)).card 7 with h'' | h''
      · exact h3 N hlo hhi hp (by omega)
      · exact h4 N hlo hhi hp h''

end OMA.R_oeis_a292570_R1_H2_R2
