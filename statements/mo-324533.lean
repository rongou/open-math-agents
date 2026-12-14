import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace OMA.S_mo_324533

open MeasureTheory

/--
MO 324533 asks which compact codimension-one hypersurfaces `Σ` in a symplectic manifold
`(M, ω)` admit an everywhere transverse symplectic vector field `X`.

As shown in Answer 1 (which the OP thanked and planned to cite), no separating closed
hypersurface `Σ` bounding a finite-volume domain `G₀` can admit such a field: the flow
`Φ_t^X` of a symplectic vector field preserves the symplectic volume measure `μ` (which
assigns positive measure to every nonempty open set), whereas pointing strictly outward
across `Σ` would map `G₀` onto a strictly larger domain `Φ '' G₀ ⊇ G₀` whose complement
`Φ '' G₀ \ G₀` contains a nonempty open collar `U`, contradicting volume preservation.

Credit: @yhay81
-/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [MeasurableSpace M]
      (μ : Measure M) [μ.IsOpenPosMeasure]
      (Φ : M ≃ᵐ M) (_hΦ : MeasurePreserving Φ μ μ)
      (G₀ : Set M) (_hG₀ : MeasurableSet G₀) (_hfin : μ G₀ < ⊤)
      (_hsub : G₀ ⊆ Φ '' G₀)
      (U : Set M) (_hU_open : IsOpen U) (_hU_ne : U.Nonempty),
      ¬ (U ⊆ Φ '' G₀ \ G₀) := by
  sorry

end OMA.S_mo_324533
