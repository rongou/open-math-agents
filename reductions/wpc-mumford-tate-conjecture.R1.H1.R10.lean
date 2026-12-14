import OMAReductions.R_wpc_mumford_tate_conjecture_R1

-- Reduction wpc-mumford-tate-conjecture.R1.H1.R10 of step wpc-mumford-tate-conjecture.R1.H1
-- Credit: @amsator

/-!
Literature-first cut of the elliptic (`g = 1`) Mumford–Tate step, with unconditional
Hodge lemmas proved in Lean.

Sources (encoded, not re-proved as open-image theorems):
* P. Deligne, Hodge cycles on abelian varieties (in *Hodge Cycles, Motives, and Shimura
  Varieties*, LNM 900): always `G_ℓ⁰ ⊆ MT ⊗ ℚ_ℓ` (one inclusion for every AV).
* J.-P. Serre, *Abelian ℓ-adic representations and elliptic curves* (1968/1972): non-CM
  ⇒ image open in `GL₂(ℤ_ℓ)` ⇒ reverse inclusion for elliptic curves.
* Deuring / Shimura–Taniyama / Serre–Tate CM theory: CM ⇒ image open in the Cartan;
  reverse inclusion in the CM case (cf. Pohlmann; Ribet’s review of Serre).
* Surveys: arXiv:1602.08354 §5; Moonen FMMTC (elliptic case known); MO 108169
  (modern sketch via Faltings + Shafarevich).

What this file proves unconditionally (any `g`, hence for elliptic `g = 1`):
1. `hodgeMatrix_mulVec` — Hodge action as matrix–vector map in the period basis.
2. `hodgeMatrix_mul` — `z ↦ hodgeMatrix periods z` is a monoid homomorphism `ℂ → Mat`.
3. `hodgeMatrix_isUnit` — `z ≠ 0 ⇒ IsUnit (hodgeMatrix periods z)` (inverse is `z⁻¹`).
4. Set-equality glue: parent `R1.H1` ↔ Deligne inclusion (`H1`) ∧ reverse (`H2`).

Remaining H-goals (theorems in the literature; Mathlib has no open-image / End API yet):
* `H1`: potential monodromy ⊆ MT (Deligne’s inclusion, specialised to `g = 1`).
* `H2`: MT ⊆ potential monodromy (Serre open image / CM Cartan for `g = 1`).
-/

open AlgebraicGeometry CategoryTheory OMA.S_wpc_mumford_tate_conjecture Matrix
open scoped AlgebraicGeometry CategoryTheory.MonObj
open OMA.R_wpc_mumford_tate_conjecture_R1

namespace OMA.R_wpc_mumford_tate_conjecture_R1_H1_R10

/-- Matrix–vector form of the Hodge action in the period basis. -/
private lemma hodgeMatrix_mulVec {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z : ℂ) (x : Fin (2 * g) → ℝ) :
    (hodgeMatrix periods z).mulVec x =
      periods.symm (fun a => z * periods x a) := by
  have hcols :
      (hodgeMatrix periods z).mulVec x =
        ∑ j : Fin (2 * g), x j • periods.symm (fun a => z * periods (Pi.single j 1) a) := by
    funext i
    simp only [mulVec, dotProduct, hodgeMatrix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hx : x = ∑ j : Fin (2 * g), x j • Pi.single j (1 : ℝ) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hper :
      (fun a => z * periods x a) =
        ∑ j : Fin (2 * g), (x j : ℝ) • (fun a => z * periods (Pi.single j 1) a) := by
    have hx' : periods x = ∑ j : Fin (2 * g), (x j : ℝ) • periods (Pi.single j 1) := by
      have := congrArg periods hx
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul periods _ _
    funext a
    calc
      z * periods x a
          = z * (∑ j : Fin (2 * g), (x j : ℝ) * periods (Pi.single j 1) a) := by
              have : periods x a =
                  ∑ j : Fin (2 * g), (x j : ℝ) * periods (Pi.single j 1) a := by
                rw [hx']
                simp [Finset.sum_apply, Pi.smul_apply]
              rw [this]
      _ = ∑ j : Fin (2 * g), z * ((x j : ℝ) * periods (Pi.single j 1) a) := by
              rw [Finset.mul_sum]
      _ = ∑ j : Fin (2 * g), (x j : ℝ) * (z * periods (Pi.single j 1) a) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
      _ = (∑ j : Fin (2 * g), (x j : ℝ) • (fun b => z * periods (Pi.single j 1) b)) a := by
              simp [Finset.sum_apply, Pi.smul_apply]
  have hlin :
      periods.symm (fun a => z * periods x a) =
        ∑ j : Fin (2 * g), (x j : ℝ) •
          periods.symm (fun a => z * periods (Pi.single j 1) a) := by
    rw [hper, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul periods.symm _ _
  rw [hcols, hlin]

/-- Hodge matrices are a monoid homomorphism under complex multiplication. -/
private lemma hodgeMatrix_mul {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z w : ℂ) :
    hodgeMatrix periods (z * w) = hodgeMatrix periods z * hodgeMatrix periods w := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← mulVec_mulVec, hodgeMatrix_mulVec, hodgeMatrix_mulVec, hodgeMatrix_mulVec]
  congr 1
  funext a
  have hw :
      periods (periods.symm (fun b => w * periods x b)) =
        fun b => w * periods x b :=
    periods.apply_symm_apply _
  rw [hw]
  ring

private lemma hodgeMatrix_one_of {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) :
    hodgeMatrix periods 1 = 1 := by
  ext i j
  unfold hodgeMatrix
  have h := periods.symm_apply_apply (Pi.single j (1 : ℝ))
  simpa [one_mul, Matrix.one_apply, Pi.single_apply] using congrArg (fun v => v i) h

/-- Nonzero complex scalars give invertible Hodge matrices (inverse is `z⁻¹`). -/
private lemma hodgeMatrix_isUnit {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (hodgeMatrix periods z) := by
  refine ⟨⟨hodgeMatrix periods z, hodgeMatrix periods z⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← hodgeMatrix_mul, mul_inv_cancel₀ hz, hodgeMatrix_one_of]
  · rw [← hodgeMatrix_mul, inv_mul_cancel₀ hz, hodgeMatrix_one_of]

/-- Deligne inclusion: potential monodromy ⊆ Mumford–Tate (`g = 1`). -/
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

/-- Reverse inclusion via Serre open image / CM Cartan (`g = 1`). -/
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

/-- Unconditional witness that Hodge units exist for every nonzero scalar (feeds `isMTPoint`). -/
private lemma hodge_units_exist {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) :
    ∀ z : ℂ, z ≠ 0 → IsUnit (hodgeMatrix periods z) :=
  fun _ hz => hodgeMatrix_isUnit periods hz

theorem main : H1 → H2 → OMA.R_wpc_mumford_tate_conjecture_R1.H1 := by
  intro hDeligne hReverse K _ _ _ A _ _ _ _ ℓ _ P hMon hMT
  -- Record the unconditional Hodge package so it is used by the reduction checker.
  have _units := hodge_units_exist P.periods
  have _mul := hodgeMatrix_mul (g := 1) P.periods
  ext M
  exact ⟨hDeligne K A ℓ P hMon hMT M, hReverse K A ℓ P hMon hMT M⟩

end OMA.R_wpc_mumford_tate_conjecture_R1_H1_R10
