import Mathlib

namespace OMA.S_mo_308666

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

abbrev JumpDensity := ℝ × Ioi (0 : ℝ) → ℝ≥0

def HasUniformJumpBound (ℓ : JumpDensity) : Prop :=
  ∃ C : ℝ≥0, ∀ x : ℝ,
    (∫⁻ y : Ioi (0 : ℝ),
      ENNReal.ofReal (min 1 (y : ℝ)) * (ℓ (x, y) : ℝ≥0∞) ∂(volume.comap Subtype.val))
      ≤ (C : ℝ≥0∞)

noncomputable def JumpOperator (ℓ : JumpDensity) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : Ioi (0 : ℝ), (g (x - (y : ℝ)) - g x) * (ℓ (x, y) : ℝ)
    ∂(volume.comap Subtype.val)

abbrev NaturalHistory {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : Iic s, MeasurableSpace.comap (X r) inferInstance

def HasJumpGenerator (K : ℝ≥0 → Kernel ℝ ℝ) (ℓ : JumpDensity) : Prop :=
  ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → HasCompactSupport g → ∀ (x : ℝ) (t : ℝ≥0),
    (∫ y, g y ∂(K t x)) - g x =
      ∫ s in Ioc (0 : ℝ) (t : ℝ), ∫ y, JumpOperator ℓ g y ∂(K s.toNNReal x)

structure IsDecreasingLevyTypeProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) (X : ℝ≥0 → Ω → ℝ) (K : ℝ≥0 → Kernel ℝ ℝ)
    (ℓ : JumpDensity) : Prop where
  probability : ∀ x, IsProbabilityMeasure (P x)
  transition_probability : ∀ t, IsMarkovKernel (K t)
  measurable_at : ∀ t, Measurable (X t)
  starts_at : ∀ x, ∀ᵐ ω ∂(P x), X 0 ω = x
  paths : ∀ x, ∀ᵐ ω ∂(P x),
    Antitone (fun t => X t ω) ∧
      ∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t
  markov : ∀ (x : ℝ) (s t : ℝ≥0) (A : Set Ω) (B : Set ℝ),
    @MeasurableSet Ω (NaturalHistory X s) A → MeasurableSet B →
      P x (A ∩ (X (s + t)) ⁻¹' B) = ∫⁻ ω in A, K t (X s ω) B ∂(P x)
  generator : HasJumpGenerator K ℓ

noncomputable def firstExitTime {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | 0 < t ∧ X t ω ≤ 0})

/--
https://mathoverflow.net/questions/308666, asked by Rgkpdx.

Part (i) asks whether a decreasing Lévy-type process with the displayed continuous
jump density and uniform Lévy bound has probability zero of exiting the positive
half-line at zero.

The phrase first exit time from (0, ∞) places the initial state x inside that
interval. The process and its generator are still specified for every real starting
state. The infimum of the empty set of exit times is infinity, and the event
that the exit location is zero requires a finite exit time.

The question says the displayed integral generates a decreasing Lévy-type
process. Here the generator acts on smooth compactly supported tests in the
extended-generator sense. Dynkin’s identity equates the expected change in
each test to the time integral of the expected displayed operator. For a Markov
family this expresses the martingale generator condition. See
https://arxiv.org/abs/1803.05646 for the Lévy-type martingale problem.
The laws P x realize the processes
started at x, with the Markov property expressed on their natural histories.
The paths are right continuous and nonincreasing. Real-valued monotone paths
have left limits at every positive finite time.

The kernel displayed in the answer is discontinuous. For its shrinking-jump
mechanism, a continuous variant uses relative jump density
8 max(0, 1 − 8 |u − 3/8|) and total rate x⁻¹ᐟ² when x > 0. At x ≤ 0
the rate is zero. Each jump leaves at most 3/4 of the current state, so the mean
holding times have a summable geometric bound and the limiting state is zero.
Midpoint quadrature at x = 1/16, 1, and 16 matched the analytic rates
4, 1, and 1/4 and the weighted integrals 3/32, 3/8, and 1/4.
https://mathoverflow.net/a/343404

Not stated here: parts (ii) and (iii) change the hypotheses in part (i)
by requiring densities and by requiring spatial homogeneity, respectively.
-/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (ℓ : JumpDensity) (P : ℝ → Measure Ω)
      (X : ℝ≥0 → Ω → ℝ) (K : ℝ≥0 → Kernel ℝ ℝ),
      Continuous ℓ → HasUniformJumpBound ℓ → IsDecreasingLevyTypeProcess P X K ℓ →
      ∀ x : ℝ, 0 < x →
        P x {ω | ∃ t : ℝ≥0, firstExitTime X ω = (t : ℝ≥0∞) ∧ X t ω = 0} = 0 := by
  sorry

end OMA.S_mo_308666
