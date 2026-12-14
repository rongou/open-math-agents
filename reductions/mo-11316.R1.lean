import OMAStatements.S_mo_11316

/-!
Credit: @bigdegenenergy

Split off the proper étale case. Such a scheme is finite étale over `Spec ℤ`;
its connected components are spectra of rings of integers unramified at all
finite primes. Minkowski's discriminant bound forces each field to be `ℚ`.
Thus in this case a real point is enough to ensure a rational point: it
excludes the empty scheme. No assumption on the finite-place points is needed.
-/

namespace OMA.R_mo_11316_R1

open AlgebraicGeometry CategoryTheory

/-- Relative dimension zero: proper étale schemes with a real point. -/
def H1 : Prop :=
  ∀ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)), Etale f → IsProper f →
    Nonempty (Spec (CommRingCat.of ℝ) ⟶ X) → Nonempty (Spec (CommRingCat.of ℚ) ⟶ X)

/-- The open remainder: the smooth structure map is not everywhere étale. -/
def H2 : Prop :=
  ∀ (X : Scheme) (f : X ⟶ Spec (CommRingCat.of ℤ)), Smooth f → IsProper f → ¬ Etale f →
    (∀ p : ℕ, ∀ _ : Fact p.Prime, Nonempty (Spec (CommRingCat.of ℚ_[p]) ⟶ X)) →
    Nonempty (Spec (CommRingCat.of ℝ) ⟶ X) → Nonempty (Spec (CommRingCat.of ℚ) ⟶ X)

theorem main : H1 → H2 → type_of% @OMA.S_mo_11316.main := by
  intro h₁ h₂ X f hs hp hfin hreal
  by_cases he : Etale f
  · exact h₁ X f he hp hreal
  · exact h₂ X f hs hp he hfin hreal

end OMA.R_mo_11316_R1
