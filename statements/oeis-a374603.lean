import Mathlib

/-!
A374603 and A374604 give the reduced numerators and denominators of a sorted
union of positive rationals. The OEIS entry compares π times its n-th rational
plus the square root of n with A002410, the nearest integer to the positive
imaginary part of the n-th nontrivial zeta zero. The source describes the two
quantities as close and reports a relative error below 0.001 from n = 100000
through n = 400000. We interpret the conjectural asymptotic comparison as
relative error tending to zero and retain the reported finite-range bound.
The source indexes from one; array index n below corresponds to rank n + 1.

Sources: https://oeis.org/A374603 and https://oeis.org/A002410
-/

namespace OMA.S_oeis_a374603

open Filter
open scoped Topology

def admissible (q : ℚ) : Prop :=
  ∃ i k m : ℕ, 0 < i ∧ 0 < k ∧ 1 ≤ m ∧ m < k.primeFactorsList.length ∧
    k.primeFactorsList.length % i = 0 ∧
    ((i + 1)^m).primeFactorsList.length % i = 0 ∧
    (∀ j < i, k.Coprime (Nat.nth Nat.Prime j)) ∧
    q = (k : ℚ) / (i + 1 : ℚ)^m

def sortedRationals (r : ℕ → ℚ) : Prop :=
  StrictMono r ∧ ∀ q, admissible q ↔ ∃ n, r n = q

/-- Number of nontrivial zeta zeros of positive height at most T, with multiplicity. -/
noncomputable def zerosThrough (T : ℝ) : ℕ :=
  ∑ᶠ s ∈ {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T},
    analyticOrderNatAt riemannZeta s

def zeroHeights (t : ℕ → ℝ) : Prop :=
  ∀ n, n + 1 ≤ zerosThrough (t n) ∧ ∀ u < t n, zerosThrough u < n + 1

noncomputable def ratio (r : ℕ → ℚ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.pi * (r n : ℝ) + Real.sqrt ((n : ℝ) + 1)) / (round (t n) : ℝ)

theorem main : ∃ (r : ℕ → ℚ) (t : ℕ → ℝ), sortedRationals r ∧ zeroHeights t ∧
    Tendsto (ratio r t) atTop (𝓝 1) ∧
    ∀ n : ℕ, 100000 ≤ n + 1 → n + 1 ≤ 400000 → |ratio r t n - 1| < 1 / 1000 := by
  sorry

end OMA.S_oeis_a374603
