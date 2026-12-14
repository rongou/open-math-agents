import Mathlib

namespace OMA.S_mo_343318

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe u

def mooreEndTime (r : Set.Ioi (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨r, Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp r.property))⟩

/-- Continuous Moore paths with positive length, as in the question. -/
abbrev MoorePath (X : Type u) [TopologicalSpace X] :=
  { p : C(Set.Ici (0 : ℝ), X) × Set.Ioi (0 : ℝ) //
    ∀ t : Set.Ici (0 : ℝ), (p.2 : ℝ) ≤ (t : ℝ) →
      p.1 t = p.1 (mooreEndTime p.2) }

/-- The endpoint fiber of the mapping path fibration of the subspace inclusion. -/
abbrev InclusionFiber {X : Type u} [TopologicalSpace X] (A : Set X) (x : A) :=
  { p : A × MoorePath X //
    p.2.val.1 ⟨0, Set.mem_Ici.mpr le_rfl⟩ = (p.1 : X) ∧
    p.2.val.1 (mooreEndTime p.2.val.2) = (x : X) }

abbrev integerCoefficients : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} ℤ)

noncomputable abbrev integerChains :=
  (singularChainComplexFunctor AddCommGrpCat.{u}).obj integerCoefficients

noncomputable def relativeHomology (X : Type u) [TopologicalSpace X] (A : Set X)
    (n : ℕ) : AddCommGrpCat.{u} :=
  (cokernel (integerChains.map
    (TopCat.ofHom (X := TopCat.of A) (Y := TopCat.of X)
      ⟨Subtype.val, continuous_subtype_val⟩))).homology n

/--
MathOverflow 343318, asked by Timo E.
https://mathoverflow.net/questions/343318

For a subspace A of X, is the relative homology in degree n isomorphic as
an abelian group to the homology of the inclusion's homotopy fiber in degree n-1?

The inclusion sentence gives A its subspace topology. The Moore path formula
gives continuous paths with positive lengths, with the compact-open topology
on maps and the product and subspace topologies on the path data. The question
calls A_j the fiber of the associated fibration. We therefore fix the endpoint
at the basepoint in A implicit in the displayed relative homotopy formula.
Mark Grant's comment confirms the endpoint convention by identifying the
fiber for a point inclusion with the based loop space.

The degree shift in the first question is represented by n = k+1, so both
degrees are nonnegative. The first question uses unadorned H, interpreted as
ordinary integral singular homology, and specifies rational coefficients
explicitly in the background paragraph. Relative chains are the cokernel
of the inclusion of the chains of A into those of X.

Degree 2 controls compared the relative and shifted fiber ranks. For a point
in the circle, the relative CW complex has no 2-cells, and the loop space
has contractible components, giving ranks 0 and 0. For a coordinate circle
in the two-torus, the sole relative 2-cell has zero boundary by the commutator
attaching word. The fiber is homotopy equivalent to the based loop space of
the second circle, giving ranks 1 and 0.
https://pi.math.cornell.edu/~hatcher/AT/ATch2.pdf

Not stated here: sufficient conditions for the isomorphism, which are the
open-ended second question, and the Sullivan model motivation.
-/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : A) (k : ℕ),
      Nonempty (relativeHomology X A (k + 1) ≅
        ((singularHomologyFunctor AddCommGrpCat.{u} k).obj integerCoefficients).obj
          (TopCat.of (InclusionFiber A x))) := by
  sorry

end OMA.S_mo_343318
