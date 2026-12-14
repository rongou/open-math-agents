import OMAStatements.S_mo_195212
import Mathlib

open MvPolynomial OMA.S_mo_195212

private noncomputable def shift : MvPolynomial ResidueField ResidueField →ₐ[ResidueField] MvPolynomial ResidueField ResidueField := aeval (fun i => X i + C i)

private lemma shift_X (i : ResidueField) : shift (X i) = X i + C i := by simp [shift]

private lemma shift_inj : Function.Injective shift := by
  let t : MvPolynomial ResidueField ResidueField →ₐ[ResidueField] MvPolynomial ResidueField ResidueField := aeval (fun i => X i - C i)
  have ht : t.comp shift = AlgHom.id _ _ := by
    ext i
    simp [t, shift_X]
  intro a b hab
  simpa [← AlgHom.comp_apply, ht] using congrArg t hab

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  refine ⟨shift, shift_inj, ?_⟩
  intro A _ _ _ g e
  obtain ⟨h, hh⟩ := e
  have sur : Function.Surjective g := by
    intro i
    refine ⟨constantCoeff (h (X i)), ?_⟩
    have he := congrArg (constantCoeff (σ := ResidueField)) (hh (X i))
    simpa [constantCoeff_eq, coeff_map, shift_X] using he
  haveI : Algebra.FiniteType (ZMod 2) ResidueField := Algebra.FiniteType.of_surjective g sur
  haveI : Module.Finite (ZMod 2) ResidueField := Algebra.IsIntegral.finite
  haveI : Finite ResidueField := Module.finite_of_finite (ZMod 2)
  exact not_finite ResidueField
