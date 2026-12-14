import Mathlib

namespace OMA.S_mo_409749

open MeasureTheory
open scoped BigOperators ComplexOrder

def IsPositiveDefinite {X : Type*} [AddCommGroup X] (C : X → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (z : Fin n → ℂ),
    0 ≤ ∑ i, ∑ j, star (z i) * C (x j - x i) * z j

/--
JustWannaKnow asks whether the first Bochner–Minlos theorem in the post still
holds when the normalized positive-definite functional is continuous in the
original topology of the locally convex space. The conclusion is that the
functional comes from a Radon measure on the strong dual.
https://mathoverflow.net/questions/409749

The parenthetical in Question 2 says that in the first theorem C is
continuous. This is `Continuous C` in the given topology on X. The first
theorem's setup uses real-valued dual pairings, so X is taken over ℝ.
Its positive-definiteness condition means that all finite quadratic sums
in the definition above are real and nonnegative.

The opening sentence takes X to be a locally convex space. Wu's §2 defines
its topology using seminorms separating points, so X is Hausdorff,
encoded by `T2Space X`.
https://link.springer.com/content/pdf/10.1007/BF02020481.pdf

The sentence specifying the Borel σ-algebra on the strong dual is encoded
by `borel (StrongDual ℝ X)`. The Radon measure in the first theorem is
interpreted as a locally finite Borel measure inner regular by compact sets.
The characteristic-functional convention is the integral of exp(i times
evaluation), as in the first theorem's conclusion.

Not stated here: Question 1 asks about bidual surjectivity and the relation
between the two dual formulations. The other half of Question 2 asks about
ordinary continuity on the dual with the representing measure on X.
This statement selects the ordinary-continuity question for the theorem
with the representing measure on the strong dual.

Controls run: in dimensions 1, 2, and 3, compared the product of cosines
with the average of the complex exponentials over all sign vectors.
For three test points and complex coefficients in each dimension,
compared the positive-definiteness sum with the average of the squared
moduli of the corresponding exponential sums, to tolerance 10⁻¹².
-/
theorem main :
    ∀ (X : Type*) [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [T2Space X]
      [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
      (C : X → ℂ), IsPositiveDefinite C → C 0 = 1 → Continuous C →
        letI := borel (StrongDual ℝ X)
        ∃ μ : Measure (StrongDual ℝ X), IsLocallyFiniteMeasure μ ∧ μ.InnerRegular ∧
          ∀ x : X, C x = ∫ f : StrongDual ℝ X, Complex.exp (Complex.I * (f x : ℂ)) ∂μ := by
  sorry

end OMA.S_mo_409749
