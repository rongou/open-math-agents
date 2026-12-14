import Mathlib

/-! # A147301: least maximizer of the radical of m*n*(n-m)
Source: https://oeis.org/A147301 -/

namespace OMA.S_oeis_a147301

def rad (k : ℕ) : ℕ := k.primeFactors.prod id

def score (n m : ℕ) : ℕ := rad (m * n * (n - m))

def candidates (n : ℕ) : Finset ℕ := Finset.Icc 1 (n / 2)

/-- Compute the least maximizer by searching only the lower half interval. -/
def a (n : ℕ) : ℕ :=
  let s := candidates n
  let best := s.sup (score n)
  let t := s.filter (fun m => score n m = best)
  if h : t.Nonempty then t.min' h else 0

theorem main : ∀ n : ℕ, 2 ≤ n →
    0 < a n ∧ a n < n ∧
    (∀ m : ℕ, 0 < m → m < n → score n m ≤ score n (a n)) ∧
    (∀ m : ℕ, 0 < m → m < n → score n m = score n (a n) → a n ≤ m) := by sorry

end OMA.S_oeis_a147301
