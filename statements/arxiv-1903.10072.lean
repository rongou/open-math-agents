import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_arxiv_1903_10072

abbrev Time := ℝ≥0

/-- Time integration against Lebesgue measure, using nonnegative time
arguments for the processes. -/
noncomputable def integrateTime {Ω : Type*} (h : Time → Ω → ℝ)
    (t : Time) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), h r.toNNReal ω

/-- The joint martingale characterization of a real Itô equation driven
by a specified Brownian motion. The square and cross-product identities
identify both the quadratic variation and the covariation with the driver. -/
def SolvesItô {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (W X σ b : Time → Ω → ℝ) (x : ℝ) : Prop :=
  let M := fun t ω => X t ω - x - integrateTime b t ω
  (∀ᵐ ω ∂P, X 0 ω = x ∧ Continuous (fun t => X t ω)) ∧
    Martingale M F P ∧
    Martingale (fun t ω => M t ω ^ 2 -
      integrateTime (fun r ω' => σ r ω' ^ 2) t ω) F P ∧
    Martingale (fun t ω => M t ω * W t ω - integrateTime σ t ω) F P

/-- First exit of the state from the open interval in Example 2.1. -/
noncomputable def exitTime {Ω : Type*} (X : Time → Ω → ℝ) (ω : Ω) : ENNReal :=
  sInf {r | ∃ t : Time, r = (t : ENNReal) ∧ 1 ≤ |X t ω|}

/-- The undiscounted running payoff up to exit, with zero terminal payoff. -/
noncomputable def payoff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X α β : Time → Ω → ℝ) : ENNReal :=
  ∫⁻ ω, (∫⁻ t in Set.Ici (0 : ℝ),
    if (ENNReal.ofReal t) < exitTime X ω then
      ENNReal.ofReal (1 - |X t.toNNReal ω + α t.toNNReal ω * β t.toNNReal ω|)
    else 0) ∂P

abbrev Action := {a : ℝ // a = -1 ∨ a = 1}

/-- The conjecture in Example 2.1, with the natural filtration of the
single driving Brownian motion and bounded Lipschitz adjoint coefficients.
The value of the game is zero, so epsilon-optimality would bound the payoff
by epsilon for every progressively measurable opposing control.
Source: https://arxiv.org/abs/1903.10072 -/
theorem main :
    ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Time → Ω → ℝ) (hW : ∀ t, StronglyMeasurable (W t)),
      IsBrownianReal W P →
      let F := Filtration.natural W hW
      ∃ ε : ENNReal, 0 < ε ∧ ε < ⊤ ∧
        ∀ (choose : Action × ℝ → Action) (σ b : Action → ℝ → ℝ),
          Measurable choose →
          (∃ K : NNReal, ∀ a,
            LipschitzWith K (σ a) ∧ LipschitzWith K (b a) ∧
            ∀ x, |σ a x| ≤ K ∧ |b a x| ≤ K) →
          ¬ ∀ α : Time → Ω → Action, IsProgressive F α →
            ∃ X Y : Time → Ω → ℝ,
              let β := fun t ω => (choose (α t ω, Y t ω)).val
              SolvesItô P F W Y (fun t ω => σ (α t ω) (Y t ω))
                (fun t ω => b (α t ω) (Y t ω)) 0 ∧
              SolvesItô P F W X β (fun _ _ => 0) 0 ∧
              payoff P X (fun t ω => (α t ω).val) β ≤ ε := by
  sorry

end OMA.S_arxiv_1903_10072
