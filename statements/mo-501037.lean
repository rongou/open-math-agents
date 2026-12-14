import Mathlib

/-!
# On hyperplanes of subspaces of $L_p(0,1)$ ($1\leq p< \infty$)

Source: https://mathoverflow.net/questions/501037
Listed on the desk as https://lefttosolve.com/p/mo-501037

The source (a MathOverflow question by M. González, asked 2025-09-30) reads, in full:
"I would like to know if each closed infinite-dimensional subspace $M$ of $L_p(0,1)$
($1<p<2$) is isomorphic to its hyperplanes. Since the answer is positive when $M$ contains a
complemented copy of $\ell_p$, it is enough to consider the case in which $M$ is strongly
embedded; equivalently, the norms $\|\cdot\|_p$ and $\|\cdot\|_1$ are equivalent on $M$. See
Section 6.4 in the book by F. Albiac and N.J. Kalton 'Topics in Banach space theory', Springer
2006."
The question has no answers or comments (checked 2026-11-30). The source states a question,
not a conjectured answer; the statement below is the universal yes/no question it asks.

Range of `p`. The title of the question says `1 ≤ p < ∞`, but the question asked in the body
is only for `1 < p < 2`; `main` states the body's question, with exactly that range.

Which part is stated. `main` says: for every real `p` with `1 < p < 2`, every closed
infinite-dimensional linear subspace `M` of the real space `L_p(0,1)` (Lebesgue measure on
`(0,1)`), and every hyperplane `H` of `M` (a closed linear subspace of `M` of codimension `1`),
`M` is isomorphic as a Banach space to `H`, i.e. there is a linear homeomorphism
`M ≃L[ℝ] H`. A proof answers the question positively; a counterexample (a closed
infinite-dimensional `M` and a closed hyperplane `H` with no linear homeomorphism) refutes it.

Conventions.
- `L_p(0,1)` is `MeasureTheory.Lp ℝ (ENNReal.ofReal p)` over `volume.restrict (Set.Ioo 0 1)`,
  real scalars. The `[Fact (1 ≤ ENNReal.ofReal p)]` binder is the instance Mathlib needs for
  the norm on `Lp`; it is a proposition, true since `1 < p`, so it adds no hypothesis.
- "Subspace" means a linear subspace; "closed" means topologically closed in the `L_p` norm.
  "Infinite-dimensional" is `¬ FiniteDimensional ℝ M`.
- "Hyperplane" means a closed subspace of codimension one, i.e. `Module.finrank ℝ (M ⧸ H) = 1`.
  Closedness is the Banach-space reading: a non-closed hyperplane is not complete, so it could
  never be isomorphic to the complete space `M`. Any two closed hyperplanes of a Banach space
  are isomorphic to each other, so "isomorphic to its hyperplanes" read as "to every closed
  hyperplane" (as stated) is the same as "to some closed hyperplane".
- "Isomorphic as Banach spaces" means there is a bounded linear bijection with bounded linear
  inverse, `Nonempty (M ≃L[ℝ] H)`; the subtypes carry the induced norms.
- The scalar field is taken to be `ℝ`, the standard reading of `L_p(0,1)` in Albiac–Kalton.
- The hypotheses on `M` and `H` are the only ones; no strongly embedded or complemented
  assumption is added, since the source treats those only as reductions.
-/

namespace OMA.S_mo_501037

open MeasureTheory

/-- The Banach space `L_p(0,1)` over `ℝ` (Lebesgue measure restricted to `(0,1)`). -/
abbrev Lp01 (p : ℝ) : Type :=
  Lp ℝ (ENNReal.ofReal p) (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Every closed infinite-dimensional subspace `M` of `L_p(0,1)`, `1 < p < 2`, is isomorphic
as a Banach space to each of its hyperplanes (closed subspaces of codimension one). -/
theorem main :
    ∀ (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)], 1 < p → p < 2 →
      ∀ M : Submodule ℝ (Lp01 p),
        IsClosed (M : Set (Lp01 p)) → ¬ FiniteDimensional ℝ M →
        ∀ H : Submodule ℝ M,
          IsClosed (H : Set M) → Module.finrank ℝ (M ⧸ H) = 1 →
          Nonempty (M ≃L[ℝ] H) := by
  sorry

end OMA.S_mo_501037
