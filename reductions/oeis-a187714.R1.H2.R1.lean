import OMAReductions.R_oeis_a187714_R1

-- Reduction oeis-a187714.R1.H2.R1 of step oeis-a187714.R1.H2
-- Credit: @dreadloop
--
-- H2 is the minimality search for m ≡ 3 (mod 12) below the least Riesel multiple of 3:
-- every such m must have some k with m * 2 ^ k - 1 prime.  The range is far too large
-- for one computation, so it is cut into two disjoint halves, each verified on its own.
-- This mirrors the accepted split of the sibling step H1 (oeis-a187714.R1.H1.R1),
-- where the search was also separated into independent cases.

namespace OMA.R_oeis_a187714_R1_H2_R1

open OMA.S_oeis_a187714

/-- Lower half of the minimality range. -/
def H1 : Prop :=
  ∀ m : ℕ, m < 3574347584857104403 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

/-- Upper half of the minimality range. -/
def H2 : Prop :=
  ∀ m : ℕ, 3574347584857104403 ≤ m → m < 7148695169714208807 → 3 ∣ m → m % 4 = 3 →
    ¬ IsRiesel m

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1.H2 := by
  intro h1 h2 m hm h3 h4
  by_cases h : m < 3574347584857104403
  · exact h1 m h h3 h4
  · exact h2 m (by omega) hm h3 h4

end OMA.R_oeis_a187714_R1_H2_R1
