import FormalConjectures.OEIS.«196698»

/-!
Lei Zhou introduced the sequence and Charles R. Greathouse IV posed the
zero-term conjecture. Transfer a seed row m along multiples of (2·(3 : ℕ)^m+2)!.
This period includes p-1 for every prime divisor of a seed candidate.
At the high end transfer only the seed offsets k>0, since a power of 3
at seed offset zero need not remain divisible by 3 after shifting k.
The middle interval is the remaining covering problem.
-/

namespace OMA.R_OeisA196698_conjecture_2_R1

open OeisA196698

/-- A seed gives simultaneous composite bands at both ends of every later row
in its factorial progression. -/
def H1 : Prop :=
  ∀ m t : ℕ, 2 ≤ m → 0 < t →
    let n := m + t * (2*(3 : ℕ)^m+2).factorial
    ∀ k < n, (k < m ∨ n < k+m) →
      (¬ ((3 : ℕ)^n + (3 : ℕ)^k + 1).Prime ∧ ¬ ((3 : ℕ)^n + (3 : ℕ)^k - 1).Prime) ∧
      (¬ ((3 : ℕ)^n - (3 : ℕ)^k + 1).Prime ∧ ¬ ((3 : ℕ)^n - (3 : ℕ)^k - 1).Prime)

/-- Arbitrarily late seeds admit a translate whose entire intervening interval
has no prime of any of the four forms. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ m > B, 2 ≤ m ∧ ∃ t > 0,
    let n := m + t * (2*(3 : ℕ)^m+2).factorial
    ∀ k : ℕ, m ≤ k → k+m ≤ n →
      (¬ ((3 : ℕ)^n + (3 : ℕ)^k + 1).Prime ∧ ¬ ((3 : ℕ)^n + (3 : ℕ)^k - 1).Prime) ∧
      (¬ ((3 : ℕ)^n - (3 : ℕ)^k + 1).Prime ∧ ¬ ((3 : ℕ)^n - (3 : ℕ)^k - 1).Prime)

theorem main : H1 → H2 → type_of% @OeisA196698.conjecture_2 := by
  intro ends middle finite
  obtain ⟨M, upper⟩ := finite.bddAbove
  obtain ⟨m, late, hm, t, ht, mid⟩ := middle M
  let n := m + t * (2*(3 : ℕ)^m+2).factorial
  have vanishes : a n = 0 := by
    by_contra ne
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < a n from Nat.pos_of_ne_zero ne)
    obtain ⟨hc, prime⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk, values⟩ := Finset.mem_biUnion.mp hc
    have small : k < n := Finset.mem_range.mp hk
    have excluded : (¬ ((3 : ℕ)^n + (3 : ℕ)^k + 1).Prime ∧ ¬ ((3 : ℕ)^n + (3 : ℕ)^k - 1).Prime) ∧
      (¬ ((3 : ℕ)^n - (3 : ℕ)^k + 1).Prime ∧ ¬ ((3 : ℕ)^n - (3 : ℕ)^k - 1).Prime) := by
      by_cases edge : k < m ∨ n < k+m
      · exact ends m t hm ht k small edge
      · exact mid k (by omega) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at values
    rcases values with rfl | rfl | rfl | rfl
    · exact excluded.1.1 prime
    · exact excluded.1.2 prime
    · exact excluded.2.1 prime
    · exact excluded.2.2 prime
  have le := upper (show n ∈ {i : ℕ | a i = 0} from vanishes)
  dsimp [n] at le
  omega

end OMA.R_OeisA196698_conjecture_2_R1
