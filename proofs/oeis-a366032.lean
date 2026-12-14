import OMAStatements.S_oeis_a366032
import Mathlib

namespace OMA.A366032Help
open OMA.S_oeis_a366032

theorem p0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
theorem p1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
theorem p2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five

theorem rb3 (k : ℕ) : replacementBottom 3 k = Nat.dist (Nat.dist 2 3) (Nat.dist 3 k) := by
  simp [replacementBottom, bottom, primePrefix, p0, p1]

theorem least7 : IsLeast (replacements 3) 7 := by
  constructor
  · refine ⟨?_, by decide, ?_⟩
    · simp [primeAt, p1]
    · rw [rb3]; decide
  · intro k ⟨h1, h2, h3⟩
    simp [primeAt, p1] at h1
    rw [rb3] at h3
    obtain ⟨j, rfl⟩ := h2
    by_contra hlt
    have : j = 2 := by omega
    subst this
    apply h3
    decide

end OMA.A366032Help

theorem OMA.solution : type_of% @OMA.S_oeis_a366032.main := by
  refine ⟨?_, OMA.A366032Help.least7, ?_⟩
  · rintro n hn ⟨k, ⟨⟨h1, h2, h3⟩, _⟩, hk⟩ hG
    have : k = OMA.S_oeis_a366032.primeAt n := by omega
    subst this
    exact h3 (hG n (by omega))
  · refine ⟨7, OMA.A366032Help.least7, ?_⟩
    simp [OMA.S_oeis_a366032.primeAt, OMA.A366032Help.p2]
