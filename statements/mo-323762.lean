import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Ring spectra whose homotopy is the ring of ordinary differential operators

Source: https://mathoverflow.net/questions/323762 (question body and top comment by Sam Gunningham,
unanswered).
Credit: @yhay81

The question asks to consider the ring of differential operators `R = ℂ[[x]][d/dx]` as a
`ℤ`-graded ring with `x` in degree `0` and `d/dx` in some nonzero degree `w ≠ 0`. In the top
comment, Sam Gunningham points out that this is impossible because the commutation relation
`[d/dx, x] = 1` is not homogeneous.

We state the existence of a nontrivial `ℤ`-graded ring `W` containing elements `x, d` with
`d * x - x * d = 1`, `x ∈ A 0`, and `d ∈ A w` for some `w ≠ 0` (which is refuted by
`OMA.disproof`).

Not stated here: filtered rings, the Rees algebra with `[d/dx, x] = h`, or `A_n`-ring spectra.
-/

namespace OMA.S_mo_323762

/-- The claim (refuted in the comments) that there exists a nontrivial `ℤ`-graded ring `W` with
elements `x ∈ A 0` and `d ∈ A w` (`w ≠ 0`) satisfying the Weyl commutation relation
`d * x - x * d = 1`. -/
theorem main :
    ∃ (W : Type) (_ : Ring W) (_ : Nontrivial W) (x d : W)
      (A : ℤ → AddSubgroup W) (_ : GradedRing A) (w : ℤ),
      d * x - x * d = 1 ∧ x ∈ A 0 ∧ d ∈ A w ∧ w ≠ 0 := by
  sorry

end OMA.S_mo_323762
