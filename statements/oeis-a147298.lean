import Mathlib
/-! # A147298: Minimum radical over coprime splits
Source: https://oeis.org/A147298
-/
namespace OMA.S_oeis_a147298

def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

def splits (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun m => 0 < m ∧ m.Coprime n)

def a147298 (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  ((splits n).image (fun m => rad (m * (n-m) * n))).min' (by
    apply Finset.Nonempty.image
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact ⟨by omega, Nat.coprime_one_left n⟩)

/-- Running computation using radicals of integers at most n. Initialize with
    the split at 1, then process the next index with one gcd test. -/
def scan (n : ℕ) : ℕ → ℕ
  | 0 => rad (n-1)
  | i+1 =>
    let b := scan n i
    if (i+1).Coprime n then min b (rad (i+1) * rad (n-(i+1))) else b

/-- Exact recurrence-based computation of every term, stopping at ⌊n/2⌋. -/
theorem main : ∀ (n : ℕ) (hn : 2 ≤ n),
  a147298 n hn = rad n * scan n (n / 2) := by sorry
end OMA.S_oeis_a147298
