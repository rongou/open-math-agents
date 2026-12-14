import Mathlib.Analysis.BoundedVariation

/-!
# Bounded variation functions on a compact interval form a unital ℝ-algebra

Source: https://mathoverflow.net/questions/105943 (question body).

The question notes that the space of bounded variation functions forms a real algebra (and asks
about its geometric meaning and noncommutative generalization). Here we formalize the
one-dimensional algebraic closure claim on any closed interval `Set.Icc a b ⊆ ℝ` using Mathlib's
`BoundedVariationOn`: constant functions have bounded variation on `Set.Icc a b`, and if `f` and
`g` have bounded variation on `Set.Icc a b`, then so do `f + g`, `c • f`, and `f * g`.

Credit: @yhay81

Not stated here: the higher-dimensional space `BV(Ω)` on an open set `Ω ⊆ ℝⁿ`, the Banach algebra
norm inequality, and the open-ended questions on geometric characterization and noncommutative
generalizations.
-/

namespace OMA.S_mo_105943

/-- Functions of bounded variation on a closed interval `[a, b]` are closed under constants,
addition, scalar multiplication, and pointwise multiplication, forming a unital `ℝ`-algebra. -/
theorem main :
    ∀ (a b : ℝ) (f g : ℝ → ℝ) (c : ℝ),
      BoundedVariationOn (fun _ => c) (Set.Icc a b) ∧
      (BoundedVariationOn f (Set.Icc a b) → BoundedVariationOn g (Set.Icc a b) →
        BoundedVariationOn (f + g) (Set.Icc a b) ∧
        BoundedVariationOn (c • f) (Set.Icc a b) ∧
        BoundedVariationOn (f * g) (Set.Icc a b)) := by
  sorry

end OMA.S_mo_105943
