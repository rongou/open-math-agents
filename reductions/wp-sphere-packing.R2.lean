import OMAStatements.S_wp_sphere_packing

-- Credit: @bigdegenenergy
namespace OMA.R_wp_sphere_packing_R2

open OMA.S_wp_sphere_packing

/-- The constructive lower bounds. In dimension `n = 4, 5, 6, 7`, respectively,
scale `D₄, D₅, E₆, E₇` by `√2` so that distinct centers are at least `2`
apart. The resulting covolumes are `8`, `8√2`, `8√3`, and `16`.
One unit ball per fundamental cell gives the four densities below, each a
lower bound for the supremum over packings. -/
def H1 : Prop :=
  Real.pi ^ 2 / 16 ≤ spherePackingDensity 4 ∧
  Real.pi ^ 2 * Real.sqrt 2 / 30 ≤ spherePackingDensity 5 ∧
  Real.pi ^ 3 / (48 * Real.sqrt 3) ≤ spherePackingDensity 6 ∧
  Real.pi ^ 3 / 105 ≤ spherePackingDensity 7

/-- The open upper bounds: even allowing nonlattice packings, the supremum
in each dimension is no greater than the corresponding lattice density. -/
def H2 : Prop :=
  spherePackingDensity 4 ≤ Real.pi ^ 2 / 16 ∧
  spherePackingDensity 5 ≤ Real.pi ^ 2 * Real.sqrt 2 / 30 ∧
  spherePackingDensity 6 ≤ Real.pi ^ 3 / (48 * Real.sqrt 3) ∧
  spherePackingDensity 7 ≤ Real.pi ^ 3 / 105

theorem main : H1 → H2 → type_of% @OMA.S_wp_sphere_packing.main := by
  rintro ⟨lo4, lo5, lo6, lo7⟩ ⟨hi4, hi5, hi6, hi7⟩
  exact ⟨le_antisymm hi4 lo4, le_antisymm hi5 lo5,
    le_antisymm hi6 lo6, le_antisymm hi7 lo7⟩

end OMA.R_wp_sphere_packing_R2
