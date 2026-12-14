import Mathlib.Analysis.Calculus.ParametricIntegral

namespace OMA.S_mo_441282

/-!
MO 441282: How to calculate the exterior derivative on manifolds of smooth mappings?

Question: Let S be a compact manifold with volume form σ and (M, ω) a symplectic
manifold. On the mapping space M = C^∞(S, M), Donaldson defines the 2-form
  Ω_f(v, w) = ∫_S ω_{f(s)}(v(s), w(s)) dμ(s).
How can one prove that Ω is closed (dΩ = 0) when ω is closed (dω = 0)?

Working in a coordinate chart E (where constant tangent vector fields have
vanishing Lie brackets, so the Cartan formula reduces to the cyclic sum of
directional derivatives), differentiating under the Bochner integral gives
  (dΩ)_f(u, v, w) = ∫_S (dω)_{f(s)}(u(s), v(s), w(s)) dμ(s).
Consequently, whenever dω = 0, we have dΩ = 0.

Credit: @yhay81
-/

/-- Donaldson's integrated 2-form on the mapping space `S → E` in a coordinate chart. -/
noncomputable def donaldsonForm {S E : Type} [MeasurableSpace S] (μ : MeasureTheory.Measure S)
    (ω : E → E → E → ℝ) (f v w : S → E) : ℝ :=
  ∫ s, ω (f s) (v s) (w s) ∂μ

/-- Directional derivative of a 2-form `ω` at `x` in direction `u`, evaluated on `(v, w)`. -/
noncomputable def dirDerivForm {E : Type} [Add E] [SMul ℝ E]
    (ω : E → E → E → ℝ) (x u v w : E) : ℝ :=
  deriv (fun t : ℝ => ω (x + t • u) v w) 0

/-- Exterior derivative of a 2-form `ω` in a coordinate chart (Cartan formula for
constant vector fields, whose Lie brackets vanish). -/
noncomputable def extDerivForm {E : Type} [Add E] [SMul ℝ E]
    (ω : E → E → E → ℝ) (x u v w : E) : ℝ :=
  dirDerivForm ω x u v w - dirDerivForm ω x v u w + dirDerivForm ω x w u v

/-- Exterior derivative of Donaldson's 2-form `Ω` on the mapping space `S → E` in a
coordinate chart. -/
noncomputable def extDerivDonaldson {S E : Type} [MeasurableSpace S] (μ : MeasureTheory.Measure S)
    [Add E] [SMul ℝ E] (ω : E → E → E → ℝ) (f u v w : S → E) : ℝ :=
  deriv (fun t : ℝ => donaldsonForm μ ω (fun s => f s + t • u s) v w) 0 -
  deriv (fun t : ℝ => donaldsonForm μ ω (fun s => f s + t • v s) u w) 0 +
  deriv (fun t : ℝ => donaldsonForm μ ω (fun s => f s + t • w s) u v) 0

/-- Dominated differentiation hypotheses along `t ↦ f + t • a` near `t = 0`,
permitting differentiation under the Bochner integral. -/
def DomDiffParam {S E : Type} [MeasurableSpace S] (μ : MeasureTheory.Measure S)
    [Add E] [SMul ℝ E] (ω : E → E → E → ℝ) (f a b c : S → E) : Prop :=
  ∃ (nhd : Set ℝ) (F' : ℝ → S → ℝ) (bound : S → ℝ),
    nhd ∈ nhds (0 : ℝ) ∧
    (∀ᶠ t in nhds (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (fun s => ω (f s + t • a s) (b s) (c s)) μ) ∧
    MeasureTheory.Integrable (fun s => ω (f s) (b s) (c s)) μ ∧
    MeasureTheory.AEStronglyMeasurable (F' 0) μ ∧
    (∀ᵐ s ∂μ, ∀ t ∈ nhd, ‖F' t s‖ ≤ bound s) ∧
    MeasureTheory.Integrable bound μ ∧
    (∀ᵐ s ∂μ, ∀ t ∈ nhd,
      HasDerivAt (fun τ : ℝ => ω (f s + τ • a s) (b s) (c s)) (F' t s) t)

/-- Exterior derivative of Donaldson's 2-form equals the integral of `dω`, and
in particular vanishes whenever `ω` is closed (`dω = 0`). -/
theorem main :
    ∀ (S E : Type) [MeasurableSpace S] (μ : MeasureTheory.Measure S)
      [AddCommGroup E] [Module ℝ E]
      (ω : E → E → E → ℝ) (f u v w : S → E),
      DomDiffParam μ ω f u v w →
      DomDiffParam μ ω f v u w →
      DomDiffParam μ ω f w u v →
      extDerivDonaldson μ ω f u v w = ∫ s, extDerivForm ω (f s) (u s) (v s) (w s) ∂μ ∧
      ((∀ x a b c, extDerivForm ω x a b c = 0) → extDerivDonaldson μ ω f u v w = 0) := by
  sorry

end OMA.S_mo_441282
