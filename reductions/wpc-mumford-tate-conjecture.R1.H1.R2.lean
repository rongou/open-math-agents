import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R2 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Serre dichotomy for the elliptic-curve Mumford–Tate step (`g = 1`).

Literature (encoded, not re-proved here):
* J.-P. Serre, *Abelian ℓ-adic representations and elliptic curves* (1968/1972):
  non-CM ⇒ ℓ-adic image open in GL₂(ℤ_ℓ) ⇒ MT conjecture for elliptic curves.
* Deuring / Shimura–Taniyama / Serre–Tate: CM ⇒ image open in the Cartan
  (units of End⊗ℤ_ℓ) ⇒ MT in the CM case.
* Survey: arXiv:1602.08354 §5; Ribet review of Serre's book; Martin Orr notes on
  images of Galois representations.
* Mathlib today: Weierstrass/EllipticCurve group law and j-invariant exist; no
  Tate-module Galois image / open-image API (TauCeti roadmap only).

The period-basis test below is the classical “Hodge commutant = scalars” reading
of non-CM on the complex torus of the `PeriodPresentation`. `H1`/`H2` are the
Serre / CM sides; `main` is classical case split.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R2

/-- Non-CM elliptic curves (Serre open-image side): Hodge commutant = scalars. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    (∀ M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ,
      (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
        ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- CM elliptic curves (Deuring / Cartan side): Hodge commutant strictly larger. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    ¬ (∀ M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ,
        (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
          ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hNonCM hCM K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  classical
  by_cases h :
    ∀ M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ,
      (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) →
        ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)
  · exact hNonCM K A ℓ P h hMon hMT
  · exact hCM K A ℓ P h hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R2
