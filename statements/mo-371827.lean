import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pointwise sequential compactness implies the BFT separation property

Source: https://mathoverflow.net/questions/371827, question body ("(BFT Theorem) ...
The following are equivalent: (1) For any reals $r < s$ and sequence $\{f_i\}_{i < \omega}$
of elements of $A$, there is an $I \subseteq \omega$ such that no $x \in X$ satisfies
$f_i(x) \le r$ for all $i \in I$ and $f_i(x) \ge s$ for all $i \notin I$; (2) $A$ is
relatively sequentially compact in $\mathbb{R}^X$ (i.e. every sequence of elements of $A$
has a convergent subsequence).").

We formalize the direction (2) ⇒ (1) for any set `X` and any subset `A : Set (X → ℝ)`:
if every sequence `f : ℕ → X → ℝ` with values in `A` has a strictly increasing subsequence
`φ : ℕ → ℕ` converging pointwise to some `g : X → ℝ`, then for any `r < s` and any such
sequence `f`, there exists `I : Set ℕ` such that no `x : X` satisfies
`(∀ i ∈ I, f i x ≤ r) ∧ (∀ i ∉ I, s ≤ f i x)`.

Credit: @yhay81

Not stated here: the converse direction of the Bourgain–Fremlin–Talagrand theorem (which
requires `X` compact Hausdorff and `A ⊆ C(X)` uniformly bounded), the countable case, or
the question's main model-theoretic inquiry on absoluteness of NIP.
-/

namespace OMA.S_mo_371827

open Filter Topology

theorem main :
    ∀ (X : Type) (A : Set (X → ℝ)),
      (∀ f : ℕ → X → ℝ, (∀ n, f n ∈ A) →
        ∃ (φ : ℕ → ℕ) (g : X → ℝ), StrictMono φ ∧
          ∀ x : X, Tendsto (fun n => f (φ n) x) atTop (𝓝 (g x))) →
      ∀ (r s : ℝ), r < s → ∀ f : ℕ → X → ℝ, (∀ n, f n ∈ A) →
        ∃ I : Set ℕ, ¬ ∃ x : X, (∀ i ∈ I, f i x ≤ r) ∧ (∀ i, i ∉ I → s ≤ f i x) := by
  sorry

end OMA.S_mo_371827
