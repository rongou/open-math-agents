import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Conjugation-averaged element in a group algebra commutes with the averaging subgroup

Source: https://mathoverflow.net/questions/468311, question body
("Let us now form `ρ = ∑_{h ∈ H} h χ h⁻¹ ∈ ℂ[S_n]`. Note that, for any `h ∈ H`, we have
`h ρ = ρ h`.").

We formalize this in the general setting of a group algebra `MonoidAlgebra k G` over a
commutative ring `k`: for any group `G`, finite subgroup `H : Subgroup G` (`[Fintype H]`),
and element `χ : MonoidAlgebra k G`, the conjugation-averaged element
`ρ = ∑ h : H, single (h : G) 1 * χ * single ((h : G)⁻¹) 1` satisfies
`single (a : G) 1 * ρ = ρ * single (a : G) 1` for every `a : H`.

Credit: @yhay81

Not stated here: the `SL(2, ℂ)`-decomposition of `im(ρ)` on `(ℂ²)^{⊗ n}` via Schur-Weyl
duality, and the Edit 1 variant without conjugation.
-/

namespace OMA.S_mo_468311

/-- For any finite subgroup `H` of `G` and `χ : MonoidAlgebra k G`, the conjugation sum
`ρ = ∑ h : H, single h 1 * χ * single h⁻¹ 1` commutes with `single a 1` for every `a : H`. -/
theorem main :
    ∀ {k G : Type} [CommRing k] [Group G] (H : Subgroup G) [Fintype H]
      (χ : MonoidAlgebra k G) (a : H),
      let ρ : MonoidAlgebra k G :=
        ∑ h : H, MonoidAlgebra.single (h : G) (1 : k) * χ * MonoidAlgebra.single ((h : G)⁻¹) (1 : k)
      MonoidAlgebra.single (a : G) (1 : k) * ρ = ρ * MonoidAlgebra.single (a : G) (1 : k) := by
  sorry

end OMA.S_mo_468311
