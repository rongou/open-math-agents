import OMAReductions.R_oeis_a386928_R1

-- Reduction oeis-a386928.R1.H3.R1 of step oeis-a386928.R1.H3
-- Credit: @dreadloop

namespace OMA.R_oeis_a386928_R1_H3_R1

open OMA.S_oeis_a386928
open Polynomial WeierstrassCurve.Affine.Point

/-- The rank bound for the lower part `29 ≤ n ≤ 60` of the range. -/
def H1 : Prop :=
  ∀ n : ℕ, 29 ≤ n → n ≤ 60 → vals.getD (n-29) 0 = 2 →
    Module.rank ℤ (E n).toAffine.Point ≤ 2

/-- The rank bound for the upper part `60 < n ≤ 87` of the range. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 87 → vals.getD (n-29) 0 = 2 →
    Module.rank ℤ (E n).toAffine.Point ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a386928_R1.H3 := by
  intro h1 h2 n hn1 hn2 hv
  by_cases h : n ≤ 60
  · exact h1 n hn1 h hv
  · exact h2 n (by omega) hn2 hv

end OMA.R_oeis_a386928_R1_H3_R1
