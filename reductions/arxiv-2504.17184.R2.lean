import OMAStatements.S_arxiv_2504_17184
import Mathlib

/-!
# Reduction of arXiv:2504.17184 (non-existence of spherical m-stiff configurations)

Source: https://arxiv.org/abs/2504.17184
Credit: @bigdegenenergy

We decompose the conjecture that no `m`-stiff configuration exists in `S^{d-1}` for `d ≥ 3` and
`m ≥ 6` into two independent, complementary cases according to dimension:

* `H1`: the 3-sphere case `d = 4` for all `m ≥ 6`. On `S^3 ⊂ ℝ^4`, the projection `x ↦ ⟨v, x⟩`
  against any unit vector `v` follows the normalized semicircle distribution `(2/π) √(1 - t²)` on
  `[-1, 1]`. Because an `m`-stiff configuration is a spherical `(2m - 1)`-design supported on at
  most `m` parallel hyperplanes, the empirical distribution of `⟨v, x⟩` on `X` must coincide with
  the unique `m`-node Gaussian quadrature rule for `(2/π) √(1 - t²)`, namely the Chebyshev-II
  quadrature with nodes `cos(rπ / (m + 1))` and weights `(2 / (m + 1)) sin²(rπ / (m + 1))` for
  `1 ≤ r ≤ m`. Rationality of the hyperplane weights `|X_r| / |X|` forces `2 cos(2π / (m + 1))` to
  be both rational and an algebraic integer, which is impossible for `m ≥ 6` since
  `1 < 2 cos(2π / (m + 1)) < 2`.
* `H2`: the complementary open remainder covering all dimensions `d ≥ 3` with `d ≠ 4` and `m ≥ 6`,
  where the Gegenbauer weight `(1 - t²)^((d - 3) / 2)` does not reduce to the trigonometric
  Chebyshev-II semicircle weight.
-/

namespace OMA.R_arxiv_2504_17184_R2

/-- The 3-sphere special case (`d = 4`): for every `m ≥ 6`, there is no `m`-stiff configuration in
`S^3 ⊂ ℝ^4`. -/
def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m →
    ¬ ∃ X : Finset (EuclideanSpace ℝ (Fin 4)), OMA.S_arxiv_2504_17184.IsStiff 4 m X

/-- The complementary open remainder (`d ≥ 3`, `d ≠ 4`): for every `d ≥ 3` with `d ≠ 4` and every
`m ≥ 6`, there is no `m`-stiff configuration in `S^{d-1} ⊂ ℝ^d`. -/
def H2 : Prop :=
  ∀ d m : ℕ, 3 ≤ d → d ≠ 4 → 6 ≤ m →
    ¬ ∃ X : Finset (EuclideanSpace ℝ (Fin d)), OMA.S_arxiv_2504_17184.IsStiff d m X

/-- Case distinction on whether the ambient dimension `d ≥ 3` equals `4` combines the `S^3`
non-existence theorem `H1` with the remaining dimensions `H2`. -/
lemma no_stiff_of_cases (h1 : H1) (h2 : H2) (d m : ℕ) (hd : 3 ≤ d) (hm : 6 ≤ m) :
    ¬ ∃ X : Finset (EuclideanSpace ℝ (Fin d)), OMA.S_arxiv_2504_17184.IsStiff d m X := by
  by_cases hd4 : d = 4
  · subst hd4
    exact h1 m hm
  · exact h2 d m hd hd4 hm

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_17184.main := by
  intro h1 h2 d m hd hm
  exact no_stiff_of_cases h1 h2 d m hd hm

end OMA.R_arxiv_2504_17184_R2
