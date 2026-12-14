import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R4 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Prime-parity cut of the elliptic (`g = 1`) Mumford–Tate step.

Serre’s open-image / CM analysis is often written first for odd ℓ and separately
checked at ℓ = 2 (image in GL₂(ℤ₂) / Cartan). Encode that split as H-goals:

* H1: MT equality for ℓ = 2.
* H2: MT equality for every odd prime ℓ.

Main: case on `ℓ = 2` vs `2 < ℓ`. Complements R2 (Serre/CM, receipt 65381) and
R3 (inclusions, 65433). Desk steps R2.H* not open until merge.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R4

/-- Elliptic MT equality at ℓ = 2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (P : PeriodPresentation K A 1),
    let ℓ := 2
    ∀ (_ : Fact ℓ.Prime),
      inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
        {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
          inPotentialClosure ℓ (2 * 1)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
        {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- Elliptic MT equality for every odd prime ℓ. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime],
    2 < ℓ →
    ∀ (P : PeriodPresentation K A 1),
      inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
        {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
          inPotentialClosure ℓ (2 * 1)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
        {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hTwo hOdd K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  by_cases hℓ : ℓ = 2
  · subst hℓ
    exact hTwo K A P ‹Fact (2 : ℕ).Prime› hMon hMT
  · have hodd : 2 < ℓ := by
      have : Nat.Prime ℓ := Fact.out
      have : 2 ≤ ℓ := Nat.Prime.two_le this
      omega
    exact hOdd K A ℓ hodd P hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R4
