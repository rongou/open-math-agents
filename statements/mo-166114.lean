import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Order.LocalExtr

/-!
# Diameter minima in the Hausdorff hyperspace of the 3-sphere

Source: https://mathoverflow.net/questions/166114/diameter-as-a-morse-function
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

Use the author's clarification that the hyperspace contains all nonempty
closed subsets and has the Hausdorff topology. The chord and angular
distances on the unit sphere give the same Hausdorff topology and order of
diameters. A regular tetrahedron on the unit equatorial sphere has chord
diameter `sqrt (8/3)`. As in Katz's diameter-extremal sets paper, an
extremum means a local minimum of diameter, with uniqueness up to
spherical congruence.
-/

namespace OMA.S_mo_166114

open TopologicalSpace

abbrev E := EuclideanSpace ℝ (Fin 4)

/-- Nonempty compact subsets of the unit 3-sphere below the tetrahedron diameter. -/
abbrev Hyperspace :=
  {K : NonemptyCompacts E // (K : Set E) ⊆ Metric.sphere 0 1 ∧
    Metric.diam (K : Set E) < Real.sqrt (8 / 3)}

noncomputable def diameter (K : Hyperspace) : ℝ := Metric.diam (K.1 : Set E)

/-- Spherical congruence induced by an orthogonal map fixing the sphere's center. -/
def Congruent (K L : Hyperspace) : Prop :=
  ∃ g : E ≃ₗᵢ[ℝ] E, g '' (K.1 : Set E) = (L.1 : Set E)

theorem main :
    ∀ K : Hyperspace, ∃ L ∈ connectedComponent K,
      IsLocalMin diameter L ∧
      ∀ M ∈ connectedComponent K, IsLocalMin diameter M → Congruent L M := by
  sorry

end OMA.S_mo_166114
