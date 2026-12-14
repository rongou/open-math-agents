import Mathlib

/-!
# Estimates for the Sobolev inequality

Source: https://mathoverflow.net/questions/303566
Credit: @ogaarden

The source asks how to prove the following estimate. If `Ω` is a bounded open subset of
`ℝ^N`, then for any `q > 1`

  `‖u‖_{L^q(Ω)} ≤ C |Ω|^{1/q} q^{1 - 1/N} ‖∇u‖_{L^N(Ω)}`   for all `u ∈ W^{1,N}_0(Ω)`,

where the constant `C > 0` depends on `N` only.

Translation notes.

* Quantifiers as in the source: for each dimension `N`, one constant `C > 0` works for
  every bounded open `Ω`, every `q > 1` and every `u`. Dimensions are `N ≥ 1`.
* `W^{1,N}_0(Ω)` is the closure of `C_c^∞(Ω)` in `W^{1,N}`. The estimate for all
  `u ∈ W^{1,N}_0(Ω)` is equivalent to the estimate for smooth `u` with compact support in
  `Ω`: the right side is continuous in `W^{1,N}`, and the left side passes to the limit
  along an a.e. convergent subsequence by Fatou's lemma. Here `u` ranges over those
  smooth functions. Functions are real valued.
* `|∇u(x)|` is the Euclidean norm of the gradient, which equals the operator norm of the
  derivative `fderiv ℝ u x` on `EuclideanSpace ℝ (Fin N)`. `|Ω|` is Lebesgue measure.
-/

namespace OMA.S_mo_303566

open MeasureTheory

/-- The source's estimate: for every `N ≥ 1` there is `C > 0` (depending on `N` only) with
`‖u‖_{L^q(Ω)} ≤ C |Ω|^{1/q} q^{1-1/N} ‖∇u‖_{L^N(Ω)}` for every bounded open `Ω ⊆ ℝ^N`, every
`q > 1` and every `u ∈ W^{1,N}_0(Ω)` (equivalently, every `u ∈ C_c^∞(Ω)`). -/
theorem main : ∀ N : ℕ, 1 ≤ N → ∃ C : ℝ, 0 < C ∧
    ∀ Ω : Set (EuclideanSpace ℝ (Fin N)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ q : ℝ, 1 < q →
        ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
          tsupport u ⊆ Ω →
            (∫ x in Ω, |u x| ^ q) ^ (1 / q) ≤
              C * (volume Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (N : ℝ)) *
                (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (N : ℝ)) ^ (1 / (N : ℝ)) := by
  sorry

end OMA.S_mo_303566
