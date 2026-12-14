import OMAReductions.R_oeis_a048820_R1
import Mathlib

/-!
# Reduction oeis-a048820.R1.H3.R1: uniqueness of the crossing fixed point

The step `H3` of `reductions/oeis-a048820.R1.lean` is the uniqueness half of the
Gayfulin–Shulga conjecture (A048820): a Minkowski question-mark function `f` meets the
fractional linear curve `x ↦ (4 + x) / (12 - 5 * x)` at most once on `(0, 1)`.

The curve is the image of the crossing interval `(5/12, 3/7)` under the increasing
Möbius map `s ↦ (5 - 2 * s) / (12 - 5 * s)` of the Stern–Brocot prefix `01101`: the
step `H3` is, up to this bijection, the assertion that `f` has at most one fixed point
in `Ioo (5/12) (3/7)`.

* `H1` is a strict strengthening of that uniqueness statement: the displacement
  `x ↦ f x - x` is strictly increasing on the whole crossing interval `(5/12, 3/7)`.
  It implies "at most one zero of the displacement" (two zeros would violate strict
  monotonicity) and is not equivalent to it: it pins down the shape of `f - id` on the
  interval, not just its zero set. This mirrors the monotonicity of `?` on `[0, 1]`,
  the classical property of Minkowski's question-mark function, transferred to the
  displacement on the concrete crossing interval.
* `H2` is the correspondence half of the bijection: every solution `s` of the curve
  equation on `(0, 1)` produces the fixed point `(5 - 2 * s) / (12 - 5 * s)` of `f`,
  and this point lies in `Ioo (5/12) (3/7)`. It is strictly weaker than the step: it
  says nothing about uniqueness of the fixed point.

`main` assembles the two: `H2` sends both curve solutions `s` and `t` to fixed points
in the crossing interval, `H1` forbids two of them (case analysis by trichotomy on
their order), and the Möbius map is injective, so `s = t`.
-/

namespace OMA.R_oeis_a048820_R1_H3_R1

open Set OMA.S_oeis_a048820

/-- The displacement `x ↦ f x - x` of every Minkowski question-mark function is strictly
increasing on the crossing interval `(5/12, 3/7)`. A strict strengthening of uniqueness
of the crossing fixed point. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →
    ∀ x ∈ Ioo (5 / 12 : ℝ) (3 / 7), ∀ y ∈ Ioo (5 / 12 : ℝ) (3 / 7),
      x < y → f x - x < f y - y

/-- The correspondence half of the Stern–Brocot bijection: every solution `s` of the
curve equation `f s = (4 + s) / (12 - 5 * s)` on `(0, 1)` gives the fixed point
`(5 - 2 * s) / (12 - 5 * s)` of `f`, lying in `Ioo (5/12) (3/7)`. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, IsMinkowskiQuestionMark f →
    ∀ s ∈ Ioo (0 : ℝ) 1, f s = (4 + s) / (12 - 5 * s) →
      (5 - 2 * s) / (12 - 5 * s) ∈ Ioo (5 / 12 : ℝ) (3 / 7) ∧
        f ((5 - 2 * s) / (12 - 5 * s)) = (5 - 2 * s) / (12 - 5 * s)

theorem main : H1 → H2 → OMA.R_oeis_a048820_R1.H3 := by
  intro hmono hcorr f hf s hs hfs t ht hft
  obtain ⟨hxs, hfxs⟩ := hcorr f hf s hs hfs
  obtain ⟨hxt, hfxt⟩ := hcorr f hf t ht hft
  rcases lt_trichotomy ((5 - 2 * s) / (12 - 5 * s)) ((5 - 2 * t) / (12 - 5 * t))
      with hlt | heq | hgt
  · -- the two fixed points would violate strict monotonicity of the displacement
    have h := hmono f hf _ hxs _ hxt hlt
    linarith [hfxs, hfxt]
  · -- the Möbius map is injective on the denominators that are nonzero here
    have hd : 12 - 5 * s ≠ 0 := by linarith [hs.2]
    have hd' : 12 - 5 * t ≠ 0 := by linarith [ht.2]
    have key : (5 - 2 * s) * (12 - 5 * t) = (5 - 2 * t) * (12 - 5 * s) :=
      (div_eq_div_iff hd hd').mp heq
    ring_nf at key
    linarith
  · have h := hmono f hf _ hxt _ hxs hgt
    linarith [hfxt, hfxs]

end OMA.R_oeis_a048820_R1_H3_R1