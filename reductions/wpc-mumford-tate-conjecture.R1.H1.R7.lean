import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R7 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Base-field isomorphism cut for the elliptic Mumford–Tate step (`g = 1`).

Complements R5 (`[K:ℚ] = 1` vs ≥2): here we split on whether `K` is literally
isomorphic to `ℚ` as fields (`Nonempty (K ≃+* ℚ)`), the classical Serre setting,
versus proper extensions. Literature (Serre 1972; Moonen FMMTC) treats both uniformly
once CM/open-image are available; the split is checkable glue pending R2.H*.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R7

/-- Elliptic MT when `K ≃+* ℚ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    Nonempty (K ≃+* ℚ) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- Elliptic MT when `K` is not isomorphic to `ℚ`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    ¬ Nonempty (K ≃+* ℚ) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hQ hExt K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  by_cases h : Nonempty (K ≃+* ℚ)
  · exact hQ K A ℓ P h hMon hMT
  · exact hExt K A ℓ P h hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R7
