import OMAReductions.R_oeis_a386928_R1

-- Reduction oeis-a386928.R1.H2.R1 of step oeis-a386928.R1.H2
-- Credit: @dreadloop

namespace OMA.R_oeis_a386928_R1_H2_R1

open OMA.S_oeis_a386928

/-- The lower half `29 ≤ n ≤ 58` of the target range: curves with table entry `1`
in the lower half have algebraic rank at most `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 29 ≤ n → n ≤ 58 → vals.getD (n - 29) 0 = 1 →
    Module.rank ℤ (E n).toAffine.Point ≤ 1

/-- The upper half `58 < n ≤ 87` of the target range: curves with table entry `1`
in the upper half have algebraic rank at most `1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 29 ≤ n → 58 < n → n ≤ 87 → vals.getD (n - 29) 0 = 1 →
    Module.rank ℤ (E n).toAffine.Point ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a386928_R1.H2 := by
  intro h1 h2 n hn1 hn2 hv
  by_cases h : n ≤ 58
  · exact h1 n hn1 h hv
  · exact h2 n hn1 (by omega) hn2 hv

end OMA.R_oeis_a386928_R1_H2_R1
