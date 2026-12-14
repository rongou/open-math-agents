import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H2.R1 of step wpc-mumford-tate-conjecture.R1.H2
-- Credit: @amsator

/-!
Literature-first cut of the higher-dimensional Mumford–Tate step (`2 ≤ g`).

Known cases vs remaining open core (Moonen FMMTC; Ribet surveys; CM theory):
* CM abelian varieties: Mumford–Tate conjecture follows from Shimura–Taniyama /
  Pohlmann (identity component of the Galois image equals the MT torus).
* Non-CM higher-dimensional AVs: open in general; special theorems of Serre
  (`End = ℤ`, dimensions 2, 6 or odd), Ribet (real multiplication), Pink, etc.
  remain as subgoals once desks unlock — not claimed here.

The CM test below is the classical Hodge-commutant reading already used for
elliptic R1.H1.R2: some real matrix commutes with every Hodge matrix but is not
a real scalar.

Sources:
* H. Pohlmann, Algebraic cycles on abelian varieties of complex multiplication type;
* J.-P. Serre, Représentations ℓ-adiques (dimensions 2, 6, odd, `End = ℤ`);
* K. Ribet, review of Serre’s ALEC; Martin Orr notes on Galois images;
* B. Moonen, Families of motives and the Mumford–Tate conjecture, Conjecture 2.3.1;
* Deligne: always `G_ℓ⁰ ⊆ MT ⊗ ℚ_ℓ`.

H-goals:
* `H1`: CM case (`2 ≤ g`) — theorem in the literature.
* `H2`: non-CM case (`2 ≤ g`) — the open Mumford–Tate conjecture proper.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1

/-- Mumford–Tate for CM abelian varieties of dimension `≥ 2` (Pohlmann / ST). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ),
    2 ≤ g →
    ∀ (P : PeriodPresentation K A g),
      (∃ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
        (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) ∧
          ¬ ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)) →
      inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ 1 →
        {M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]) |
          inPotentialClosure ℓ (2 * g)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
        {M | isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M}

/-- Mumford–Tate for non-CM abelian varieties of dimension `≥ 2` (open in general). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ),
    2 ≤ g →
    ∀ (P : PeriodPresentation K A g),
      ¬ (∃ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
          (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) ∧
            ¬ ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)) →
      inPotentialClosure ℓ (2 * g)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
        isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ 1 →
        {M : Matrix.GeneralLinearGroup (Fin (2 * g)) (AlgebraicClosure ℚ_[ℓ]) |
          inPotentialClosure ℓ (2 * g)
            (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
        {M | isMTPoint (2 * g) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H2 := by
  intro hCM hNonCM K _ _ _ A _ _ _ _ ℓ _ g hg P hMon hMT
  classical
  by_cases h :
    ∃ M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ,
      (∀ z : ℂ, z ≠ 0 → M * hodgeMatrix P.periods z = hodgeMatrix P.periods z * M) ∧
        ¬ ∃ c : ℝ, M = c • (1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ)
  · exact hCM K A ℓ g hg P h hMon hMT
  · exact hNonCM K A ℓ g hg P h hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H2_R1
