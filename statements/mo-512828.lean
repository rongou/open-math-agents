import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Infinitely many supports of principal divisors of fixed cardinality

Source: https://mathoverflow.net/questions/512828
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

We ask whether the set in the source is always infinite. We present a
smooth projective curve as a smooth proper integral scheme of relative
dimension one over the field. Proper curves over a field are projective
(Stacks Project, Lemma 33.43.4, https://stacks.math.columbia.edu/tag/0A26).

For a curve, the codimension-one points are the closed points. The
support of a principal divisor consists of the points at which its
nonzero rational function has order of vanishing different from zero.
-/

namespace OMA.S_mo_512828

open AlgebraicGeometry CategoryTheory

universe u

/-- The finite sets of cardinality n which occur as supports of principal divisors. -/
def principalSupports (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (n : ℕ) : Set (Finset C) :=
  {Z | Z.card = n ∧
    ∃ f : C.functionField, f ≠ 0 ∧ (↑Z : Set C) = Function.support (Scheme.ord f)}

theorem main :
    ∀ (p : ℕ), p.Prime →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
        (C : Scheme.{u}) [IsIntegral C] (π : C ⟶ Spec (CommRingCat.of k))
        [IsProper π] [SmoothOfRelativeDimension 1 π] (n : ℕ), 2 ≤ n →
        letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian π
        (principalSupports C n).Infinite := by
  sorry

end OMA.S_mo_512828
