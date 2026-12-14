import Mathlib

open scoped BigOperators

namespace OMA.S_oeis_a076099

noncomputable def firstUnused (used : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ used}

noncomputable def initialTerms (used : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let x := firstUnused used
    x :: initialTerms (x :: used) k

noncomputable def lastTerm (n : ℕ) (used init : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ init ++ used ∧ ∃ t : ℕ, init.prod * m = t ^ n}

/-- Entries preceding row n + 1. -/
noncomputable def preceding : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let used := preceding n
    let init := initialTerms used n
    lastTerm (n + 1) used init :: init ++ used

theorem main : ∀ n : ℕ, 0 < n →
    let used := preceding (n - 1)
    let init := initialTerms used (n - 1)
    (lastTerm n used init : ℚ) =
      ∏ p ∈ init.prod.factorization.support,
        (p : ℚ) ^ ((init.prod.factorization p : ℤ) - n) := by
  sorry

end OMA.S_oeis_a076099
