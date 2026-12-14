import Mathlib

namespace OMA.S_mo_482538

/-- MathOverflow 482538 (Motives and birational invariance):
Using Artin motives over `ℚ` for a finite Galois extension with group `G`,
0-dimensional smooth projective varieties correspond to finite `G`-sets
(with birational equivalence = isomorphism = `G`-equivariant bijection),
and their rational Artin motives correspond to the `ℚ`-linear permutation
representations `X → ℚ`. There exist finite `G`-sets `X` and `Y` that are
not `G`-equivariantly bijective yet have isomorphic `ℚ[G]`-permutation
representations (realized by `G = S₃` via the Brauer relation
`S₃/1 ⊔ S₃/S₃ ⊔ S₃/S₃` vs `S₃/⟨(12)⟩ ⊔ S₃/⟨(12)⟩ ⊔ S₃/⟨(123)⟩`). -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G)
      (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (_ : MulAction G X) (_ : MulAction G Y),
      (¬ ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x) ∧
      ∃ Φ : (X → ℚ) ≃ₗ[ℚ] (Y → ℚ),
        ∀ (g : G) (f : X → ℚ) (y : Y),
          Φ (fun x => f (g⁻¹ • x)) y = Φ f (g⁻¹ • y) := by
  sorry

end OMA.S_mo_482538
