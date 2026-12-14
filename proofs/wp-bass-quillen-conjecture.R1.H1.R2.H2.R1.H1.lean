import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1
import Mathlib

/-!
# Univariate zero-dimensional case of local Bass-Quillen

When `R` is a field, `Polynomial R` is a Euclidean domain and hence a principal ideal
domain. Transporting `IsPrincipalIdealRing` along `MvPolynomial.uniqueAlgEquiv R (Fin 1)`
makes `MvPolynomial (Fin 1) R` a principal ideal domain, over which every finitely
generated projective (hence torsion-free) module is free by the structure theorem for
finitely generated modules over a PID (`Module.free_of_finite_type_torsion_free'`).
-/

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro R _ _ _ hF _ P _ _ _ _ _
  let _ : Field R := hF.toField
  let e : MvPolynomial (Fin 1) R ≃+* Polynomial R :=
    (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingEquiv
  have _ : IsPrincipalIdealRing (MvPolynomial (Fin 1) R) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  exact Module.free_of_finite_type_torsion_free'
