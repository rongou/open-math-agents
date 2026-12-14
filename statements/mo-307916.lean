import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Basic

/-!
# Countable unions of discrete subspaces are universally meager

Source: https://mathoverflow.net/questions/307916 (question body of unanswered question).

The question states Todorcevic's definition of a universally meager subset $A$ of a topological
space $X$ (for every Baire space $Y$ and every continuous nowhere-constant map $f \colon Y \to X$,
$f^{-1}[A]$ is meager in $Y$) and quotes his characterization that (under large cardinals) a
metric space is universally meager if and only if it is a countable union of discrete subspaces.
The backward direction holds in ZFC for any $T_1$ space $X$ and any topological space $Y$: every
countable union of discrete subspaces of a $T_1$ space is universally meager.

Here meager is formalized by Mathlib's `IsMeagre` (`(f ⁻¹' (⋃ n, D n))ᶜ ∈ residual Y`), and
nowhere-constant means that for every nonempty open set `U : Set Y`, there exist `y₁, y₂ ∈ U`
with `f y₁ ≠ f y₂`.

Credit: @yhay81

Not stated here: the converse implication under arbitrarily large Woodin cardinals, the
nonexistence of uncountable universally meager separable metric spaces, and the consistency
questions in $L$.
-/

namespace OMA.S_mo_307916

/-- Every countable union of discrete subspaces of a `T1Space` `X` is universally meager: its
preimage under any continuous nowhere-constant map `f : Y → X` is meager in `Y`. -/
theorem main :
    ∀ {X Y : Type*} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
      (D : ℕ → Set X), (∀ n, DiscreteTopology (D n)) →
      ∀ (f : Y → X), Continuous f →
        (∀ U : Set Y, IsOpen U → U.Nonempty → ∃ y₁ ∈ U, ∃ y₂ ∈ U, f y₁ ≠ f y₂) →
        IsMeagre (f ⁻¹' (⋃ n, D n)) := by
  sorry

end OMA.S_mo_307916
