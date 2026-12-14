import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Extension of an isometric group action to the Hilbert completion

Source: https://mathoverflow.net/questions/49335 (question body).

In constructing a Hilbert space `H_E` as the Cauchy completion of the real pre-Hilbert space
`E(ℚ̄) ⊗ ℝ` equipped with the Néron–Tate height pairing, the question observes that the action
of `Gal(ℚ̄/ℚ)` by isometries extends naturally to an isometric action on the completion `H_E`.
We formalize this general fact: for any real pre-Hilbert space `V` (`InnerProductSpace ℝ V`)
and any group `G` acting on `V` by linear isometries `ρ : G →* (V ≃ₗᵢ[ℝ] V)`, there is a
unique group homomorphism `ρ̂ : G →* (UniformSpace.Completion V ≃ₗᵢ[ℝ] UniformSpace.Completion V)`
extending `ρ` on the canonical image of `V`, and every `ρ̂ g` preserves the inner product on
`UniformSpace.Completion V`.

Credit: @yhay81

Not stated: whether Hilbert spaces associated to elliptic curves via the Néron–Tate height
pairing have been studied in the literature.
-/

open UniformSpace

namespace OMA.S_mo_49335

/-- Any action of a group `G` by linear isometries on a real pre-Hilbert space `V` extends
uniquely to an action by linear isometries on the Cauchy completion `Completion V`. -/
theorem main :
    ∀ (G V : Type) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (ρ : G →* (V ≃ₗᵢ[ℝ] V)),
      ∃! ρHat : G →* (Completion V ≃ₗᵢ[ℝ] Completion V),
        ∀ (g : G) (v : V), ρHat g (v : Completion V) = ((ρ g v : V) : Completion V) := by
  sorry

end OMA.S_mo_49335
