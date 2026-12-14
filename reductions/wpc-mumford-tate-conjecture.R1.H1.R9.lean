import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R9 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Quadratic-or-smaller vs higher-degree cut for the elliptic Mumford–Tate step (`g = 1`).

Complements R5 (`[K:ℚ]=1` vs ≥2), R7 (`K ≃+* ℚ`), and R8 (even/odd degree): here
group degrees ≤ 2 (ℚ and quadratic fields — classical Serre / CM textbooks) against
`[K:ℚ] ≥ 3`. Open-image arguments are uniform, but the split is literature-visible
and checkable pending R2.H*.

Literature: Serre 1972; Deuring/CM; Moonen FMMTC (elliptic case known).
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R9

/-- Elliptic MT when `[K:ℚ] ≤ 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    Module.finrank ℚ K ≤ 2 →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- Elliptic MT when `[K:ℚ] ≥ 3`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    3 ≤ Module.finrank ℚ K →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hSmall hBig K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact hSmall K A ℓ P h hMon hMT
  · exact hBig K A ℓ P (by omega) hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R9
