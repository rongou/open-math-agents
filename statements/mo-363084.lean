import Mathlib

namespace OMA.S_mo_363084

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable def integratedDrift {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ)
    (x₀ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ + B t ω + ∫ s in (0 : ℝ)..(t : ℝ), f (B s.toNNReal ω)

noncomputable def centerPath (x₀ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ + ∫ s in (0 : ℝ)..t, v s

noncomputable def tubeMass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (φ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (P {ω | ∃ r : ℝ, r < ε ∧ ∀ t ≤ T, |X t ω - φ (t : ℝ)| ≤ r}).toReal

noncomputable def proposedL {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (t x v : ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ ω, ENNReal.ofReal ((v - f (B t.toNNReal ω + x)) ^ 2) ∂P

noncomputable def proposedAction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (T : ℝ≥0) (x₀ : ℝ) (v : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) (T : ℝ), proposedL P B f t (centerPath x₀ v t) (v t)

/--
MathOverflow https://mathoverflow.net/questions/363084, asked by user158968.
Credit @evnsnclr.

For the equation dX(t) = f(B(t)) dt + dB(t), the asker conjectures that the
Onsager–Machlup integrand along a path at time t is one half of the
expectation of (v − f(B(t) + x))². Here x is the path value and v its velocity.

The displayed SDE uses standard real Brownian motion B. It specifies no
initial value, so the integrated equation and comparison paths share a fixed
arbitrary deterministic initial value x₀. The drift is measurable and its
time integral is assumed to exist almost surely, as required by the term
f(B(t)) dt. The expectation in the proposed formula is over B at the same
time t. Nonnegative integrals retain its value even if it diverges. The
real action difference is evaluated on pairs with finite proposed actions.

The comment https://mathoverflow.net/questions/363084#comment915904_363084
uses path tubes of radius ε over a horizon T. We use the supremum norm on
[0,T] and positive T. The final comment points to Equation (2.1) of
https://users.sussex.ac.uk/~md326/MAP.pdf. We use the small-ball ratio
convention of that paper's Theorem 3.2, which fixes action differences.
The local integrand in the question is integrated along absolutely
continuous paths with square-integrable velocity, the usual finite-energy
comparison paths for the Brownian diffusion in the question.

Controls on [0,1]. For f = 0 and f = 1, the action difference between the
paths t and 0 at x₀ = 0 is respectively 0.5 and −0.5, giving the usual
Brownian and shifted Brownian tube ratios. For f(x) = x, the paths
t + t²/2 and 0 give a proposed difference of 43/120 and a proposed
ratio of about 0.698840. Shifting the driving Brownian path by t
gives the same displacement of X and a limiting ratio of about 0.606531
from the Gaussian endpoint density shift.

Not stated here: the classical f(X(t)) formula quoted as background, and
the separate drift-only question raised in the comments.
-/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∀ f : ℝ → ℝ, Measurable f →
      ∀ (T : ℝ≥0), 0 < T →
      ∀ x₀ : ℝ,
        (∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ ↦ f (B s.toNNReal ω)) volume 0 (T : ℝ)) →
        ∀ v w : ℝ → ℝ,
          MemLp v 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) →
          MemLp w 2 (volume.restrict (Icc (0 : ℝ) (T : ℝ))) →
          proposedAction P B f T x₀ v < ⊤ →
          proposedAction P B f T x₀ w < ⊤ →
          Tendsto (fun ε ↦
            tubeMass P (integratedDrift B f x₀) T (centerPath x₀ v) ε /
              tubeMass P (integratedDrift B f x₀) T (centerPath x₀ w) ε)
            (𝓝[>] (0 : ℝ))
            (𝓝 (Real.exp ((proposedAction P B f T x₀ w).toReal -
              (proposedAction P B f T x₀ v).toReal))) := by
  sorry

end OMA.S_mo_363084

