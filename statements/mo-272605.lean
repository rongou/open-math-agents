import Mathlib

namespace OMA.S_mo_272605

/-- The subgroup of totally real units fixed by complex conjugation `conj`. -/
def realUnits {U : Type} [CommGroup U] (conj : U →* U) : Subgroup U where
  carrier := {u | conj u = u}
  mul_mem' {a b} ha hb := by
    change conj (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one conj
  inv_mem' {a} ha := by
    change conj a⁻¹ = a⁻¹
    rw [map_inv, ha]

/-- Hasse's theorem on the unit index `Q = [U : μ · U⁺]` of a CM (in particular, imaginary
biquadratic) number field: if `U` is an abelian group with an involution `conj` and a finite
cyclic subgroup `roots` of roots of unity inverted by `conj` such that `u * (conj u)⁻¹ ∈ roots`
for all `u : U`, then the Hasse unit index `(roots ⊔ realUnits conj).index` divides `2`. -/
theorem main :
    ∀ (U : Type) [CommGroup U] (conj : U →* U) (roots : Subgroup U)
      [Finite roots] [IsCyclic roots],
      (∀ u : U, conj (conj u) = u) →
      (∀ w : U, w ∈ roots → conj w = w⁻¹) →
      (∀ u : U, u * (conj u)⁻¹ ∈ roots) →
      (roots ⊔ realUnits conj).index ∣ 2 := by
  sorry

end OMA.S_mo_272605
