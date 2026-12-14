import Mathlib

/-!
# Flatness of a homogeneous quasi-coherent sheaf on the formal plane from flatness on lines through the origin?

Source: https://mathoverflow.net/questions/49614
Credit: @bufoproover

Let F be a quasi-coherent sheaf on Spec ℂ[[t,h]] obtained by completing a
graded ℂ[t,h]-module, with t and h both of degree 1. Suppose that for
infinitely many distinct a ∈ ℂ, the pullback of F to
Spec (ℂ[[t,h]]/(t − ah)) is free over ℂ[[t,h]]/(t − ah).
Must F be flat? The statement below gives the affirmative answer.

In the affine module formulation, t and h are the variables with indices
0 and 1 in `Fin 2`, respectively. The polynomial module is an internal
direct sum of integer-indexed homogeneous pieces, with no boundedness or
finite generation assumption. Completion is (t,h)-adic. The completed
module is regarded as a module over ℂ[[t,h]] via the canonical
identification of this ring with the completed polynomial ring.
Pullback along a line is ordinary extension of scalars to the quotient
by (t − ah). All complex slopes are allowed, and no lines outside this
family are counted. Freeness on a line means having a module basis,
with no restriction on its cardinality.
-/

namespace OMA.S_mo_49614

abbrev Poly := MvPolynomial (Fin 2) ℂ

abbrev Series := MvPowerSeries (Fin 2) ℂ

noncomputable def originIdeal : Ideal Poly :=
  MvPolynomial.idealOfVars (Fin 2) ℂ

noncomputable def completionEquiv : Series ≃+* AdicCompletion originIdeal Poly :=
  (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) ℂ).toRingEquiv

noncomputable def lineIdeal (a : ℂ) : Ideal Series :=
  Ideal.span
    {MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.C a * MvPowerSeries.X (1 : Fin 2)}

def IsGraded (M : Type*) [AddCommGroup M] [Module Poly M] : Prop :=
  letI : Module ℂ M := Module.compHom M (MvPolynomial.C : ℂ →+* Poly)
  ∃ G : ℤ → Submodule ℂ M,
    DirectSum.IsInternal G ∧
      SetLike.GradedSMul
        (MvPolynomial.weightedHomogeneousSubmodule ℂ (fun _ : Fin 2 => (1 : ℤ))) G

theorem main :
    ∀ (M : Type*) [AddCommGroup M] [Module Poly M], IsGraded M →
      letI : Module Series (AdicCompletion originIdeal M) :=
        Module.compHom (AdicCompletion originIdeal M) completionEquiv.toRingHom
      Set.Infinite {a : ℂ | Module.Free (Series ⧸ lineIdeal a)
        (TensorProduct Series (Series ⧸ lineIdeal a) (AdicCompletion originIdeal M))} →
      Module.Flat Series (AdicCompletion originIdeal M) := by
  sorry

end OMA.S_mo_49614
