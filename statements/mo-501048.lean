import Mathlib

namespace OMA.S_mo_501048

open CategoryTheory

universe u

/-- The free condensed abelian group on the condensed set represented by a compact Hausdorff space. -/
noncomputable def freeCondensedAb (X : CompHaus.{u}) : CondensedAb.{u} :=
  Condensed.freeAb.obj X.toCondensed

/--
Internally projective condensed abelian groups, asked by Cedric Brendel.
https://mathoverflow.net/questions/501048

Is the free condensed abelian group on every extremally disconnected compact Hausdorff space
internally projective? This uses the formulation in the first bullet asking whether
the tensor products ℤ[S] ⊗ ℤ[T] ≅ ℤ[S × T] are again projective. The same bullet specifies
that T is extremally disconnected, as is S in the opening paragraph. Thus S and T
range over Mathlib's Stonean spaces, the extremally disconnected compact Hausdorff spaces.
Their product carries the product topology and is taken in compact Hausdorff spaces.
The groups and projectivity are in Mathlib's universe-indexed category of sheaves of
abelian groups on compact Hausdorff spaces with the coherent topology.

As a finite control, for cardinalities m and n from 0 through 3, the ordered pairs
index the m*n basis elements of the tensor product of the two free abelian groups.
Enumerating the pairs in both factor orders gave the expected basis indices.
The counterexample cited in the thread uses S = T = βℕ (Clausen and Scholze,
Proposition 3.7 and Warning 3.8, https://people.mpim-bonn.mpg.de/scholze/Complex.pdf#page=26).

Not stated here: the question about arbitrary projective tensor factors and the analogous
questions for condensed or complete modules, since the post singles out the free generators
in condensed abelian groups as its central case.
-/
theorem main : ∀ S T : Stonean.{u},
    Projective (freeCondensedAb (CompHaus.of (S × T))) := by
  sorry

end OMA.S_mo_501048
