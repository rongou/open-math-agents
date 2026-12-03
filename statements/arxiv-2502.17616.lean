import Mathlib

/-!
# Weighted extremal polynomials on smooth Jordan arcs

Source: https://arxiv.org/html/2502.17616, Conjecture 1.7.
The disk formulation uses Poisson measure and the variational expression for
the reciprocal diagonal kernel in https://arxiv.org/html/2602.05428.
-/

namespace OMA.S_arxiv_2502_17616

/-- A regular parametrization with Hölder continuous first derivative. -/
def IsSmoothJordanArc (K : Set ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ) (α C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 ≤ C ∧
    Set.InjOn γ (Set.Icc 0 1) ∧ γ '' Set.Icc 0 1 = K ∧
    DifferentiableOn ℝ γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin γ (Set.Icc 0 1) t ≠ 0) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖derivWithin γ (Set.Icc 0 1) t - derivWithin γ (Set.Icc 0 1) u‖ ≤
        C * |t - u| ^ α

noncomputable def extremalValue (K : Set ℂ) (ρ : ℂ → ℝ)
    (z₀ : Option ℂ) (n : ℕ) : ℝ :=
  sInf {v | ∃ P : Polynomial ℂ,
    (match z₀ with
    | none => P.Monic ∧ P.natDegree = n
    | some z => P.natDegree ≤ n ∧ P.eval z = 1) ∧
    v = sSup ((fun z => ρ z * ‖P.eval z‖) '' K)}


open MeasureTheory Filter
open scoped Topology BigOperators

def disk : Set ℂ := Metric.ball 0 1
def angles : Set ℝ := Set.Ico 0 (2 * Real.pi)

noncomputable def circlePoint (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The probability measure of boundary angles viewed from w in the disk. -/
noncomputable def angleMeasure (w : ℂ) : Measure ℝ :=
  (volume.restrict angles).withDensity (fun θ =>
    ENNReal.ofReal ((1 - ‖w‖ ^ 2) /
      (2 * Real.pi * ‖circlePoint θ - w‖ ^ 2)))

/-- A disk uniformization in the chart z ↦ 1/(z-a), extending to the boundary.
Infinity corresponds to zero in this chart. -/
def IsUniformization (K : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  Set.BijOn f disk (insert 0 ((fun z : ℂ => (z - a)⁻¹) '' Kᶜ)) ∧
    DifferentiableOn ℂ f disk ∧
    ContinuousOn f (Metric.closedBall 0 1) ∧ f 0 = 0 ∧ deriv f 0 ≠ 0

noncomputable def boundaryPoint (a : ℂ) (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  a + (f (circlePoint θ))⁻¹

def HasHardyTrace (F : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  DifferentiableOn ℂ F disk ∧
    (∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫ θ in angles, ‖F ((r : ℂ) * circlePoint θ)‖ ^ 2) ≤ C) ∧
    ∀ᵐ θ ∂(volume.restrict angles),
      Tendsto (fun r : ℝ => F ((r : ℂ) * circlePoint θ))
        (𝓝[<] (1 : ℝ)) (𝓝 (g θ))

/-- The reciprocal diagonal kernel is the minimum squared norm at value one.
For each arc point the boundary norm includes the traces on both sides. -/
noncomputable def reciprocalKernel (b : ℝ → ℂ) (w : ℂ) : ℝ :=
  sInf {v | ∃ (F : ℂ → ℂ) (g : ℝ → ℂ), HasHardyTrace F g ∧ F w = 1 ∧
    let boundaryNorm := fun θ => ∑ᶠ t : {t // t ∈ angles ∧ b t = b θ}, ‖g t.val‖ ^ 2
    Integrable boundaryNorm (angleMeasure w) ∧
      v = ∫ θ, boundaryNorm θ ∂(angleMeasure w)}

noncomputable def entropy (b : ℝ → ℂ) (ρ : ℂ → ℝ) (w : ℂ) : ℝ := by
  classical
  exact if (∀ᵐ θ ∂(angleMeasure w), 0 < ρ (b θ)) ∧
        Integrable (fun θ => Real.log (ρ (b θ))) (angleMeasure w)
    then Real.exp (∫ θ, Real.log (ρ (b θ)) ∂(angleMeasure w))
    else 0

theorem main :
    ∀ (K : Set ℂ), IsSmoothJordanArc K →
      ∀ a ∈ K, ∀ f : ℂ → ℂ, IsUniformization K a f →
        ∀ w ∈ disk, ∀ ρ : ℂ → ℝ, UpperSemicontinuousOn ρ K →
          (∀ z ∈ K, 0 ≤ ρ z) →
          let z₀ := if w = 0 then none else some (a + (f w)⁻¹)
          let c := if w = 0 then ‖deriv f 0‖⁻¹ else ‖w‖
          let b := boundaryPoint a f
          Tendsto (fun n => extremalValue K ρ z₀ n / c ^ n)
            atTop (𝓝 (entropy b ρ w * reciprocalKernel b w)) := by
  sorry

end OMA.S_arxiv_2502_17616
