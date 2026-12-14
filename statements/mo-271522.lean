import Mathlib

namespace OMA.S_mo_271522

/-- MathOverflow 271522 (On tetrahedral Artin representation):
A tetrahedral 2-dimensional Galois representation factoring through
`SL(2, 𝔽₃)` (the double cover of `A₄`, with central element `-1` acting as `-I`)
cannot be obtained as (a component of) an automorphic induction of a 1-dimensional
character from a degree 2 or degree 3 extension:
1. `SL(2, 𝔽₃)` has no subgroup of index 2.
2. `SL(2, 𝔽₃)` has a unique subgroup `H` of index 3, which is normal and non-abelian (`Q₈`).
3. For any 2-dimensional complex representation `ρ : SL(2, 𝔽₃) →* GL₂(ℂ)` with
   `ρ (-1) = -1`, the restriction of `ρ` to `H` is irreducible (admits no nonzero
   common eigenvector). -/
theorem main :
    let G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
    (∀ H : Subgroup G, H.index ≠ 2) ∧
    (∃! H : Subgroup G, H.index = 3) ∧
    (∀ H : Subgroup G, H.index = 3 →
      H.Normal ∧
      ¬ (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
      ∀ (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ),
        ρ (-1) = -1 →
        ∀ v : Fin 2 → ℂ, v ≠ 0 →
          ¬ (∀ h ∈ H, ∃ c : ℂ, (ρ h).val.mulVec v = c • v)) := by
  sorry

end OMA.S_mo_271522
