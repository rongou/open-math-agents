import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R8 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Parity-of-degree cut for the elliptic Mumford–Tate step (`g = 1`).

Complements R5 (`[K:ℚ]=1` vs ≥2) and R7 (`K ≃+* ℚ`): here split number fields by
whether `[K:ℚ]` is even or odd. Serre open-image / CM arguments are uniform in the
degree, but the parity split is a standard arithmetic packaging (signatures / real
places interact with even/odd degree) and gives checkable H-goals pending R2.H*.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R8

/-- Elliptic MT when `[K:ℚ]` is even. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    Even (Module.finrank ℚ K) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- Elliptic MT when `[K:ℚ]` is odd. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    Odd (Module.finrank ℚ K) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hEven hOdd K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  cases Nat.even_or_odd (Module.finrank ℚ K) with
  | inl h => exact hEven K A ℓ P h hMon hMT
  | inr h => exact hOdd K A ℓ P h hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R8
