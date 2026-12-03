import Mathlib

/-!
# A supremum of continuous convex functions on [0, 1] is continuous (finite-valued case)

Source: https://arxiv.org/abs/2205.00730, the Lemma labelled `lem:element` (Rolf Andreasson
and Robert J. Berman, "Sharp bounds on the height of K-semistable Fano varieties I, the toric
case").

The lemma: let `f : [0,1] → ]-∞, ∞]` be of the form `f(t) = sup_{p ∈ 𝒫} f_p(t)`, where the
`f_p` are continuous convex functions on `[0,1]`. Then `f` is continuous on `[0,1]`.

Conventions: the family is `F : P → ℝ → ℝ` over a nonempty index type `P`, with each `F p`
continuous and convex on `Set.Icc 0 1`; `f t = ⨆ p, F p t`. We state the case where `f` is
finite, i.e. for each `t ∈ [0,1]` the values `F p t` are bounded above (otherwise `⨆` in `ℝ`
is not the supremum).

Credit: @yhay81

Not stated: the case where `f` takes the value `+∞`, where the lemma as printed fails
(`f_p(t) = p t` for `p ∈ ℕ` gives `f(0) = 0` and `f(t) = +∞` for `t > 0`); the paper's height
bounds for K-semistable Fano varieties.
-/

namespace OMA.S_arxiv_2205_00730

theorem main : ∀ (P : Type) [Nonempty P] (F : P → ℝ → ℝ),
    (∀ p, ContinuousOn (F p) (Set.Icc 0 1)) → (∀ p, ConvexOn ℝ (Set.Icc 0 1) (F p)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove (Set.range fun p => F p t)) →
    ContinuousOn (fun t => ⨆ p, F p t) (Set.Icc 0 1) := by
  sorry

end OMA.S_arxiv_2205_00730
