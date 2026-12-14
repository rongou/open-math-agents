import Mathlib

/-!
# Convex regions with the least kissing number among regions of given area and perimeter

Source: https://mathoverflow.net/questions/346563

For a convex region `C` in the plane, its kissing number `K₀(C)` is the largest number of copies
of `C` (in any orientation) that can be placed around a central copy `C₀` of `C`, all touching
`C₀`, with no two of the regions overlapping. The comments note that `K₀(C) ≥ 6` for every
convex region, and that regular `n`-gons (`n ≥ 5`) and disks have kissing number `6`, while long
thin regions have large kissing numbers.

**Question.** Given values `A` and `P`, which convex region `C` with area `A` and perimeter `P` has
the least `K₀`? Is it always an ellipse?

`main` states yes: if an ellipse `E` has the same area and the same perimeter as a convex region
`C`, then every arrangement of `n` copies of `E` kissing `E` gives an arrangement of `n` copies
of `C` kissing `C`, that is `K₀(E) ≤ K₀(C)`. (For a convex region the isoperimetric inequality
`P ^ 2 ≥ 4 π A` guarantees that such an ellipse exists.)

Formalization. The plane is `ℂ`, with Lebesgue measure as area and the one-dimensional Hausdorff
measure of the boundary as perimeter. A convex region is a compact convex set with nonempty
interior. A copy of `C` in any orientation is the image of `C` under a rotation followed by a
translation, `z ↦ u * z + v` with `‖u‖ = 1`. Two regions overlap when their interiors meet, and
a copy touches `C₀ = C` when it meets `C`. The ellipse with semi-axes `a, b > 0` is
`{z | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1}`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_346563

open MeasureTheory

def IsConvexRegion (C : Set ℂ) : Prop :=
  IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty

def copy (C : Set ℂ) (u v : ℂ) : Set ℂ :=
  (fun z => u * z + v) '' C

def Kisses (C : Set ℂ) (n : ℕ) : Prop :=
  ∃ (u v : Fin n → ℂ), (∀ i, ‖u i‖ = 1) ∧
    (∀ i, (copy C (u i) (v i) ∩ C).Nonempty) ∧
    (∀ i, Disjoint (interior (copy C (u i) (v i))) (interior C)) ∧
    Pairwise fun i j => Disjoint (interior (copy C (u i) (v i))) (interior (copy C (u j) (v j)))

def ellipse (a b : ℝ) : Set ℂ :=
  {z | (z.re / a) ^ 2 + (z.im / b) ^ 2 ≤ 1}

theorem main : ∀ C : Set ℂ, IsConvexRegion C → ∀ a b : ℝ, 0 < a → 0 < b →
    volume (ellipse a b) = volume C →
    Measure.hausdorffMeasure 1 (frontier (ellipse a b)) = Measure.hausdorffMeasure 1 (frontier C) →
    ∀ n : ℕ, Kisses (ellipse a b) n → Kisses C n := by
  sorry

end OMA.S_mo_346563
