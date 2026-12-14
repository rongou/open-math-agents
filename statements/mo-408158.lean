import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OMA.S_mo_408158
noncomputable section

/-! MathOverflow 408158. Use the final topology for all real translation orbits
of path laws. It is independent of the martingale and diffusion conditions.
The driving Brownian motion lives on the canonical space itself. We allow any
common filtration there and use the elementary-process L2 definition of Ito
integration. The continuous coordinate increment supplies the continuous
version of the integral. -/

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev PathR := C(Time, ℝ)
scoped instance pathMeas : MeasurableSpace PathR := borel PathR
scoped instance pathBorel : BorelSpace PathR := ⟨rfl⟩
abbrev Law := ProbabilityMeasure PathR
abbrev Info := Time → MeasurableSpace PathR

def shift (a : ℝ) (x : PathR) : PathR := x + ContinuousMap.const Time a

def orbit (P : Law) (a : ℝ) : Law :=
  P.map (show Continuous (shift a) from continuous_id.add continuous_const).measurable.aemeasurable

def orbitTopology : TopologicalSpace Law :=
  ⨆ P : Law, TopologicalSpace.coinduced (orbit P) inferInstance

def inc (s t : Time) (x : PathR) : ℝ := x t - x s

/-- Joint probabilities specify both the Gaussian law and independence from the past. -/
def Wiener (μ : Measure PathR) (F : Info) (W : PathR → PathR) : Prop :=
  Measurable W ∧ (∀ t, Measurable[F t] (fun x => W x t)) ∧
  μ {x | W x 0 = 0} = 1 ∧
  ∀ s t : Time, s ≤ t → ∀ A, MeasurableSet[F s] A → ∀ B : Set ℝ, MeasurableSet B →
    μ (A ∩ (inc s t ∘ W) ⁻¹' B) =
      μ A * gaussianReal 0 (Real.toNNReal (t.val - s.val)) B

def SquareMart (μ : Measure PathR) (F : Info) : Prop :=
  (∀ t : Time, Measurable[F t] (fun x : PathR => x t) ∧
    MemLp (fun x : PathR => x t) 2 μ) ∧
  ∀ s t : Time, s ≤ t → ∀ A, MeasurableSet[F s] A →
    (∫ x, A.indicator (inc s t) x ∂μ) = 0

/-- Finite sums of predictable rectangles paired with their elementary integrals
at time t. Overlapping intervals are allowed by linearity. -/
inductive Elementary (F : Info) (W : PathR → PathR) (t : Time) :
    (Time → PathR → ℝ) → (PathR → ℝ) → Prop
  | rect (s u : Time) (hs : s ≤ u) (hu : u ≤ t) (A : Set PathR)
      (hA : MeasurableSet[F s] A) (c : ℝ) :
      Elementary F W t (fun r x => if r ∈ Ioc s u then A.indicator (fun _ => c) x else 0)
        (A.indicator (fun x => c * inc s u (W x)))
  | add {H K J L} : Elementary F W t H J → Elementary F W t K L →
      Elementary F W t (fun r x => H r x + K r x) (fun x => J x + L x)

/-- Closure of the graph of the elementary integral in the two L2 spaces.
The first error is integrated over time and paths, the second over paths. -/
def Ito (μ : Measure PathR) (F : Info) (W : PathR → PathR)
    (σ : Time × ℝ → ℝ) : Prop :=
  ∀ t : Time, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ H J, Elementary F W t H J ∧
      (∫⁻ r in Ioc (0 : Time) t, ∫⁻ x,
        ENNReal.ofReal ((σ (r, x r) - H r x)^2) ∂μ) < ε ∧
      (∫⁻ x, ENNReal.ofReal ((inc 0 t x - J x)^2) ∂μ) < ε

def diffusions : Set Law :=
  {P | ∃ (F : Info) (W : PathR → PathR) (σ : Time × ℝ → ℝ),
    Monotone F ∧ (∀ t, F t ≤ pathMeas) ∧ SquareMart P.toMeasure F ∧
    Wiener P.toMeasure F W ∧ Measurable σ ∧ Ito P.toMeasure F W σ}

theorem main :
    @IsClosed Law orbitTopology diffusions ∧
    (∀ P : Law, ∀ a : ℝ, orbit P a ∈ diffusions ↔ P ∈ diffusions) ∧
    (∃ P : Law, ¬ @IsOpen Law orbitTopology ({P} : Set Law)) := by
  sorry

end
end OMA.S_mo_408158
