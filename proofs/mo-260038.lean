import OMAStatements.S_mo_260038
import Mathlib

/-! Disproof: take `A = ℚ[X]` and the zero prime. The localization is the field `ℚ`-like fraction
field `K`, its maximal ideal is zero, so its adic completion is `K` itself, a field. Then the
completion's fraction field equals the completion, the quotient module is zero, and no injective
linear map from the (nonzero) residue field into it exists. -/

namespace OMA.X260038

open IsLocalRing

abbrev K0 := Localization.AtPrime (⊥ : Ideal (Polynomial ℚ))

theorem frac : IsFractionRing (Polynomial ℚ) K0 := by
  simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal (Polynomial ℚ)).primeCompl)

theorem isFieldK : IsField K0 := by
  letI := frac
  exact (IsFractionRing.toField (Polynomial ℚ) : Field K0).toIsField

theorem maxbot : maximalIdeal K0 = ⊥ := isField_iff_maximalIdeal_eq.mp isFieldK

instance complete : IsAdicComplete (maximalIdeal K0) K0 := by
  rw [maxbot]; infer_instance

abbrev C0 := AdicCompletion (maximalIdeal K0) K0

noncomputable def eqv : K0 ≃ₐ[K0] C0 := AdicCompletion.ofAlgEquiv (maximalIdeal K0)

theorem isFieldC : IsField C0 :=
  (eqv.symm.toRingEquiv.toMulEquiv).isField isFieldK

theorem domC : IsDomain C0 := isFieldC.isDomain

theorem surjC : Function.Surjective (algebraMap C0 (FractionRing C0)) := by
  letI := domC
  exact (IsFractionRing.surjective_iff_isField (R := C0) (K := FractionRing C0)).mpr isFieldC

end OMA.X260038

open OMA.X260038 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260038.main) := by
  intro h
  letI := domC
  obtain ⟨-, i, hi, -⟩ := @h (Polynomial ℚ) _ _ _ ⊥ _ domC
  have hz : ∀ x, i x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (i x)
    rw [← hy]
    obtain ⟨c, rfl⟩ := surjC y
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c, rfl⟩
  have : (1 : (⊥ : Ideal (Polynomial ℚ)).ResidueField) = 0 := hi (by rw [hz, hz])
  exact one_ne_zero this
