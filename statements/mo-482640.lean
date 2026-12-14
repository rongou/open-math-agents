import Mathlib

/-!
# Expanding degree-two circle maps are conjugate to the doubling map

Source: https://mathoverflow.net/questions/482640, comments on the question. To the question
whether two piecewise linear degree-two circle maps with all slopes larger than `1` are
conjugate, a commenter answers that they are conjugate to `x ↦ 2x` "by a bi-hölder homeo,
without assuming C¹ nor piecewise linear, just Lipschitz", and explains: the inverses are
contractions, the contraction principle gives a unique conjugating homeomorphism "of the form
identity + bounded", which is `1`-periodic and passes to the quotient `ℝ/ℤ`.

Conventions: a degree-two circle map is given by a lift `F : ℝ → ℝ`, continuous with
`F (x + 1) = F x + 2`. "Slopes larger than one" is the expanding condition
`λ |x - y| ≤ |F x - F y|` for some `λ > 1` (a piecewise linear increasing lift whose slopes
are all larger than `1` satisfies it with `λ` the smallest slope). The conclusion is a
homeomorphism `h` of `ℝ` that commutes with `x ↦ x + 1` (so it descends to a homeomorphism
of `ℝ/ℤ`), conjugates `F` to `x ↦ 2x`, and differs from the identity by a bounded function.

Credit: @yhay81

Not stated: the bi-Hölder regularity of `h`, its uniqueness, and the question's own main
interest (maps with one slope larger than `3` and one smaller than `1`).
-/

namespace OMA.S_mo_482640

theorem main : ∀ F : ℝ → ℝ, Continuous F → (∀ x, F (x + 1) = F x + 2) →
    (∃ l : ℝ, 1 < l ∧ ∀ x y, l * |x - y| ≤ |F x - F y|) →
    ∃ h : ℝ ≃ₜ ℝ, (∀ x, h (x + 1) = h x + 1) ∧ (∀ x, h (F x) = 2 * h x) ∧
      ∃ C : ℝ, ∀ x, |h x - x| ≤ C := by
  sorry

end OMA.S_mo_482640
