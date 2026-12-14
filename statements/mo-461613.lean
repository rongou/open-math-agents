import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Tactic.NormNum

/-!
# Continuous selection of minimizing Riemannian midpoints on a subinterval

Source: https://mathoverflow.net/questions/461613, by Cave Johnson.
Credit: @lzhzju

The issue is the choice among minimizing segments. We assume that at each
endpoint a minimizing segment exists, as it does on a complete connected
Riemannian manifold. A constant-speed minimizing segment is characterized by
the distances between its parameter values. The interval must have positive
length; any such interval contains a nondegenerate closed subinterval.
-/

namespace OMA.S_mo_461613

open Set Manifold Bundle
open scoped Manifold ContDiff ENNReal

def IsSegment {M : Type} [EMetricSpace M] {x y : M} (γ : Path x y) : Prop :=
  edist x y < ⊤ ∧ ∀ s t : unitInterval,
    edist (γ s) (γ t) = ENNReal.ofReal |(s : ℝ) - (t : ℝ)| * edist x y

noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [EMetricSpace M] [SecondCountableTopology M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M]
      (x : M) (endpoint : C(unitInterval, M)),
      (∀ t, ∃ γ : Path x (endpoint t), IsSegment γ) →
      ∃ Γ : (t : unitInterval) → Path x (endpoint t),
        (∀ t, IsSegment (Γ t)) ∧ ∃ a b : unitInterval, a < b ∧
          ContinuousOn (fun t => Γ t half) (Icc a b) := by
  sorry

end OMA.S_mo_461613
