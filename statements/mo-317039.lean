import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Bases

/-!
# Urysohn embedding of separable metric spaces into the Hilbert cube `[0, 1]^ℕ`

Source: https://mathoverflow.net/questions/317039 (question body and comments 2–3).
The question asks about compactifications of metrizable / second-countable spaces without
full Axiom of Choice, and comments 2–3 recall that every separable metrizable space embeds
into the Hilbert cube `[0, 1]^ℕ` and thereby admits a compact Hausdorff (indeed metrizable)
compactification as the closure of its image.

Conventions: `X` is a separable `MetricSpace` (`TopologicalSpace.SeparableSpace X`), and
the Hilbert cube is `ℕ → Set.Icc (0 : ℝ) 1` with the product topology. We prove that there
exists a topological embedding `φ : X → (ℕ → Set.Icc (0 : ℝ) 1)` (`Topology.IsEmbedding φ`)
whose image has compact closure `IsCompact (closure (Set.range φ))`.

Credit: @yhay81

Not stated: choiceless (ZF / DC / BPI) set-theoretic independence results for Tychonoff
compactifications.
-/

namespace OMA.S_mo_317039

theorem main :
    ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X],
      ∃ φ : X → (ℕ → Set.Icc (0 : ℝ) 1),
        Topology.IsEmbedding φ ∧ IsCompact (closure (Set.range φ)) := by
  sorry

end OMA.S_mo_317039
