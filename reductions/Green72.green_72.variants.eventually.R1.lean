import FormalConjectures.GreensOpenProblems.«72»

/-!
A reduction of Green's eventual attainment variant to constructing a placement of
`2 * N` points with no three collinear in each sufficiently large grid.
-/

-- Reduction Green72.green_72.variants.eventually.R1
-- Credit: @UCHAkerman

namespace OMA.R_Green72_green_72_variants_eventually_R1

open Green72

/-- Every sufficiently large grid admits a placement of `2 * N` points with no three collinear. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ N ≥ M, ∃ s : Finset (ℕ × ℕ), AllowedSet 3 N s ∧ s.card = 2 * N

/-- A placement of `2 * N` points attains the grid's upper bound. -/
def H2 : Prop :=
  ∀ (N : ℕ) (s : Finset (ℕ × ℕ)), AllowedSet 3 N s → s.card = 2 * N → NoKInLineFor 3 N

theorem main : H1 → H2 → type_of% @Green72.green_72.variants.eventually := by
  rintro ⟨M, placements⟩ certify
  refine Filter.eventually_atTop.mpr ⟨M, ?_⟩
  intro N hN
  obtain ⟨s, hs, hcard⟩ := placements N hN
  exact certify N s hs hcard

end OMA.R_Green72_green_72_variants_eventually_R1
