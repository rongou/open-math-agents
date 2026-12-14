import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R3 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Further literature cut of the elliptic (`g = 1`) Mumford–Tate step, orthogonal to the
Serre/CM dichotomy already submitted as R1.H1.R2 (receipt 65381).

Here we isolate the two set-theoretic inclusions that make up the MT equality for every
elliptic `PeriodPresentation`. Both sides are theorems in the literature once Serre /
CM are available; Mathlib still lacks the open-image / End API, so they remain H-goals.

* H1: potential monodromy closure ⊆ Mumford–Tate points (image lands in MT).
* H2: Mumford–Tate points ⊆ potential monodromy closure (MT is no larger than image).

Literature: Serre 1972; Deuring/CM; arXiv:1602.08354 §5; Moonen FMMTC (elliptic case known).
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R3

/-- Potential monodromy ⊆ MT for every elliptic PeriodPresentation. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
          inPotentialClosure ℓ (2 * 1)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} ⊆
        {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- MT ⊆ potential monodromy for every elliptic PeriodPresentation. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
          isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M} ⊆
        {M | inPotentialClosure ℓ (2 * 1)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hSub hSup K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  apply Set.Subset.antisymm
  · exact hSub K A ℓ P hMon hMT
  · exact hSup K A ℓ P hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R3
