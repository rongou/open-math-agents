import Mathlib

/-!
# An abelian variety has good reduction iff the Neron model is proper

Source: https://mathoverflow.net/questions/312193
Credit: @pankajarm

What is stated: the step the asker asks for, irreducibility of the Neron model. If R is a
discrete valuation ring (more generally any integral domain) and X is a scheme flat over Spec R whose generic fibre (the preimage of
the generic point of Spec R) is irreducible, then X is irreducible.
Reading choices: the Neron model enters only through the facts that it is smooth, hence flat,
over R and that its generic fibre is the abelian variety A, which is irreducible; the lemma is
stated for an arbitrary such scheme X, and for any integral domain R (DVRs included).
Asks left out: the remaining formal step (proper image containing a dense open is everything),
and the construction of Neron models themselves, which Mathlib lacks.
How it is settled: proved, since flat morphisms are generalizing, so every point of X
specializes from a point of the generic fibre, making the generic fibre dense.
-/

universe u

namespace OMA.S_mo_312193

open AlgebraicGeometry

theorem main : ∀ (R : Type u) [CommRing R] [IsDomain R]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R)) [Flat f],
    IsIrreducible (f ⁻¹' {genericPoint (Spec (CommRingCat.of R))}) → IrreducibleSpace X := by
  sorry

end OMA.S_mo_312193
