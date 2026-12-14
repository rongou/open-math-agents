import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R1 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Split the elliptic-curve Mumford–Tate step (`g = 1`) into the two inclusions that make up
set equality of potential monodromy closure with Mumford–Tate points.

* `H1`: every potential-monodromy point is a Mumford–Tate point (Galois image ⊆ MT).
* `H2`: every Mumford–Tate point lies in the potential-monodromy closure (MT ⊆ image).

Parent `R1.H1` is exactly `H1 ∧ H2` at `g = 1` (with the identity-membership hypotheses
already discharged in `wpc-mumford-tate-conjecture.R1`). Literature attack still follows
Serre (non-CM open image) / CM Cartan theory, but either inclusion can be tackled as its
own step once this reduction merges.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R1

/-- Galois / potential-monodromy points are Mumford–Tate points (`g = 1`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    inPotentialClosure ℓ (2 * 1)
      (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
    isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
    ∀ M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]),
      inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M →
        isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M

/-- Mumford–Tate points lie in the potential-monodromy closure (`g = 1`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    inPotentialClosure ℓ (2 * 1)
      (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
    isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
    ∀ M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]),
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M →
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hSub hSup K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  ext M
  exact ⟨hSub K A ℓ P hMon hMT M, hSup K A ℓ P hMon hMT M⟩

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R1
