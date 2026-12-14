import Mathlib

namespace OMA.S_mo_233842

/-- The coordinate ring `ℚ[t², t³, z]` of the singular surface `y² = x³` in `𝔸³_ℚ`,
realized as the subring of `ℚ[z][t]` consisting of polynomials with vanishing `t¹`-coefficient. -/
def cuspidalSurfaceRing : Subring (Polynomial (Polynomial ℚ)) where
  carrier := { p | p.coeff 1 = 0 }
  mul_mem' {p q} hp hq := by
    change (p * q).coeff 1 = 0
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [Finset.Nat.antidiagonal_zero, hp, hq]
  one_mem' := by
    change (1 : Polynomial (Polynomial ℚ)).coeff 1 = 0
    simp [Polynomial.coeff_one]
  add_mem' {p q} hp hq := by
    change (p + q).coeff 1 = 0
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    rw [Polynomial.coeff_add, hp, hq, add_zero]
  zero_mem' := by simp
  neg_mem' {p} hp := by
    change (-p).coeff 1 = 0
    change p.coeff 1 = 0 at hp
    rw [Polynomial.coeff_neg, hp, neg_zero]

/-- Without assuming the source surface `X'` is nonsingular, the local ring at the generic point
of an irreducible curve on `X'` need not be a discrete valuation ring: on the singular surface
`Spec ℚ[t², t³, z]`, there is a nonzero prime ideal (the singular curve `t² = t³ = 0`) whose
localization is not a discrete valuation ring. -/
theorem main :
    ∃ p : PrimeSpectrum cuspidalSurfaceRing,
      p.asIdeal ≠ ⊥ ∧ ¬ IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) := by
  sorry

end OMA.S_mo_233842
