import Mathlib

namespace OMA.S_mo_81261

open MvPolynomial

/-- The coordinate ring of the nodal curve `xy = 0` over `ℂ`. -/
abbrev NodalRing : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ Ideal.span ({X (0 : Fin 2) * X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ))

/-- For the reduced singular complex algebra `A = ℂ[x, y] / (xy)` and the character `χ` at the
origin `(0, 0)`, there exists a pointwise derivation `δ : A →ₗ[ℂ] ℂ` over `χ` that does not
extend to a `ℂ`-derivation on any principal open neighborhood `A_f` with `χ(f) ≠ 0`. -/
theorem main :
    ∃ (χ : NodalRing →ₐ[ℂ] ℂ) (δ : NodalRing →ₗ[ℂ] ℂ),
      (∀ a b : NodalRing, δ (a * b) = δ a * χ b + χ a * δ b) ∧
      ∀ (f : NodalRing) (hf : χ f ≠ 0) (D : Derivation ℂ (Localization.Away f) (Localization.Away f))
        (χ_loc : Localization.Away f →ₐ[ℂ] ℂ),
        (∀ a : NodalRing, χ_loc (algebraMap NodalRing (Localization.Away f) a) = χ a) →
        ¬ ∀ a : NodalRing, χ_loc (D (algebraMap NodalRing (Localization.Away f) a)) = δ a := by
  sorry

end OMA.S_mo_81261
