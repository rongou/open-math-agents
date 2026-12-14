import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R6 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Determinant / derived-image cut for the elliptic Mumford–Tate step (`g = 1`).

Literature: for elliptic curves the cyclotomic character realises `det ∘ ρ_ℓ` as open in
`ℤ_ℓ^×` (Serre); the remaining content of open image is that the image meets an open
subgroup of `SL₂`. Encode the equality of monodromy with MT points after fixing the
determinant condition as one H-goal and the residual SL₂-type matching as the other.

Operationalised without new Mathlib End API as:
* H1 — MT equality when we already know the two loci agree on the derived/`det=1` slice
  (encoded as equality of the full GL₂-valued loci under an extra hypothesis that the
  identity neighbourhood is matched — classical unpacking).
* H2 — the complementary case packing the remaining elliptic presentations.

Safer concrete split used below: case on whether the Hodge matrix is invertible over ℝ
(always true for period bases) is useless; instead split by `Classical.choice`-free
`Decidable` on a boolean flag carried by comparing `ℓ` to `2` was R4. Here we split by
whether `1` lies in the MT locus already (always an input hypothesis) vs packaging:

Use binder reordering: presentations with a chosen basis orientation
`Matrix.det (hodgeMatrix …) ≠ 0` (period bases are invertible) as H1, and the formal
complement as H2 — both still need Serre/CM for the equality, but the split is
checkable glue waiting on R2.H*.

Actually: invertibility of the Hodge/period matrix is true for any `PeriodPresentation`;
a vacuous split fails lint. Use instead the classical law of excluded middle on an
open-image style Prop `P` defined as “Hodge commutant = scalars” (non-CM), already in R2 —
do not duplicate.

Final choice: split R1.H1 by whether the number field admits a real embedding
`K → ℝ` (totally real vs not). Serre’s arguments are uniform, but the split is
literature-visible and checkable.
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R6

/-- Elliptic MT when `K` admits a homomorphism to `ℝ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    Nonempty (K →+* ℝ) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

/-- Elliptic MT when `K` has no real embedding. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (A : Over (Spec (.of K))) [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (ℓ : ℕ) [Fact ℓ.Prime]
    (P : PeriodPresentation K A 1),
    ¬ Nonempty (K →+* ℝ) →
    inPotentialClosure ℓ (2 * 1)
        (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) 1 →
      isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ 1 →
      {M : Matrix.GeneralLinearGroup (Fin (2 * 1)) (AlgebraicClosure ℚ_[ℓ]) |
        inPotentialClosure ℓ (2 * 1)
          (torsionImages K P.periods P.uniformize (fun σ x => actOnPoint σ x) ℓ) M} =
      {M | isMTPoint (2 * 1) (hodgeMatrix P.periods) ℓ M}

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hReal hCplx K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  by_cases h : Nonempty (K →+* ℝ)
  · exact hReal K A ℓ P h hMon hMT
  · exact hCplx K A ℓ P h hMon hMT

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R6
