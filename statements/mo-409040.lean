import Mathlib

/-!
# The bottom block of the row-operation matrix

Source: https://mathoverflow.net/questions/409040
Credit: @marcusbuffett
-/

namespace OMA.S_mo_409040

/-- The codomain is split into the top and bottom rows after applying the
invertible row-operation map (E). If the top block is onto and the bottom
block vanishes, the bottom projection composed with (E) has kernel equal to
the image of (A). Pulling the standard basis of the top block back through
(E) gives the proposed basis of that image. -/
theorem main :
    ∀ {m r s : ℕ} (A : (Fin m → ℝ) →ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ)))
      (E : ((Fin r → ℝ) × (Fin s → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ))),
      Function.Surjective (fun x => (E (A x)).1) →
      (∀ x, (E (A x)).2 = 0) →
      let E₂ := (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap
      A.range = E₂.ker ∧
      let v : Fin r → (Fin r → ℝ) × (Fin s → ℝ) :=
        fun i => E.symm (Pi.single i 1, 0)
      LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = A.range := by
  sorry

end OMA.S_mo_409040
