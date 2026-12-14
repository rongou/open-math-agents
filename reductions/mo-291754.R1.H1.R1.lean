import OMAReductions.R_mo_291754_R1

/-!
# Climbing `mo-291754.R1.H1`: split the membership into its two conjuncts

The existing proof on `main` computes the 120 integer points on the sphere of
radius `sqrt 74`.  The step is the assertion that `sqrt 74` belongs to the set
of radii `r` with `0 <= r` and `100 <= #(spherePoints r)`.  This reduction
separates the two components: positivity of the radius, and the finite count of
integer points on the sphere of radius `sqrt 74`.

The second component is a finite computation over the box `[-8, 8]^3`; the
first one is `Real.sqrt_nonneg`.
-/

namespace OMA.R_mo_291754_R1_H1_R1

open OMA.S_mo_291754

/-- The proposed radius is non-negative. -/
def H1 : Prop := 0 ≤ Real.sqrt 74

/-- The sphere of radius `sqrt 74` carries at least 100 integer points. -/
def H2 : Prop := 100 ≤ (spherePoints (Real.sqrt 74)).ncard

theorem main : H1 → H2 → OMA.R_mo_291754_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_291754_R1_H1_R1
