import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# OEIS A171889: gaps between zeros in Van Eck's sequence

Source: https://oeis.org/A171889 and conjecture (ii) at https://oeis.org/A181391
Credit: @cphysics2001

After the first zero, the entry immediately following a zero in A181391
is its distance from the preceding zero. Thus the terms of A171889 after
its initial zero are precisely the completed gap lengths.

Sloane describes the gaps near position n as roughly log base 10 of n.
We interpret this as asymptotic equivalence for the empirical mean of the
completed gaps among the first n terms of A181391. This is the statistic
in Benjamin Chaffin's linked experiment:
https://oeis.org/A181391/a181391_5.png
-/

namespace OMA.S_oeis_a171889

/-- The first n terms, most recent first. The empty list represents n = 0. -/
def history : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    match history n with
    | [] => [0]
    | x :: xs =>
      (if x ∈ xs then xs.idxOf x + 1 else 0) :: x :: xs

/-- The sum of the completed gaps telescopes to the distance from the
first zero (position 1) to the last one. The mean is zero until there
are two zeros, a finite initial convention. -/
noncomputable def meanGap (n : ℕ) : ℝ :=
  let h := history n
  ((n - 1 - h.idxOf 0 : ℕ) : ℝ) / ((h.count 0 - 1 : ℕ) : ℝ)

theorem main :
    Filter.Tendsto (fun n : ℕ => meanGap n / (Real.log n / Real.log 10))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a171889
