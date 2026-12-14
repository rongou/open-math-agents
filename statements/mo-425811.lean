import Mathlib

/-!
# Equivalence of weak and weak-* convergence for sequences and reflexivity

Source: https://mathoverflow.net/questions/425811
Asked by gerw. Lean statement credit: @evnsnclr.

Must a nonseparable Banach space be reflexive if weak and weak-* convergence
agree for every sequence in its continuous dual and every proposed limit?

The opening sentence specifies a Banach space and its topological dual.
We use the usual real or complex scalar convention for Banach spaces via `RCLike`,
norm completeness for the Banach hypothesis, and `StrongDual` for the continuous
dual with its operator norm. The definition of (WS) quantifies over all dual
sequences, indexed by `ℕ` with filter `atTop`, and all dual limits. The two
convergence predicates use the weak topology on the continuous dual and the
weak-* topology induced by evaluations at points of the original space.
The final question specifies nonseparability, taken in the norm topology.
Reflexivity means surjectivity of the canonical evaluation map into the
continuous bidual.

Not stated here: the reflexive-to-(WS) direction and the separable case are
given as background, as are the comparisons of topologies and the Schur property.

M. González identifies bounded scalar sequences ℓ∞ as a counterexample.
https://mathoverflow.net/questions/425811#comment1094563_425811

Controls compared 16,400 exact rational evaluations in dimensions 0 through 3.
For sequences of functionals with coefficients scaled by 1/n or (-1)^n,
the weak evaluation at a bidual vector agreed with the weak-* evaluation at
its corresponding primal vector. These finite-dimensional spaces are separable.
-/

namespace OMA.S_mo_425811

open Filter Topology TopologicalSpace

def HasWS (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (f : ℕ → StrongDual 𝕜 X) (g : StrongDual 𝕜 X),
    Tendsto (fun n => toWeakSpace 𝕜 (StrongDual 𝕜 X) (f n)) atTop
        (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) g)) ↔
      Tendsto (fun n => StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual g))

theorem main :
    ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X],
      ¬ SeparableSpace X → HasWS 𝕜 X →
        Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  sorry

end OMA.S_mo_425811
