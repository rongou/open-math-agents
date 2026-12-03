import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Deterministic bounds for the reweighted tanh gain

Source: https://mathoverflow.net/questions/203964/optimization-with-random-matrix

The Euclidean quotient is evaluated for nonzero states and injective square
reweighting matrices, so its denominator is positive. The modulus of every
complex eigenvalue bounds the optimum from below. The Euclidean operator
norm bounds it from above, and positive rescaling of the matrix rescales the
optimum exactly. The lower bound follows from the tangent map at zero and
the cancellation of the real and imaginary cross terms.

The fixed matrix with rows `(2, -1)` and `(4, -2)` squares to zero and has
optimized tanh gain at least `27 / (85 * log 2)`. The state used for this
bound is `log 2` times `(1, 2)`.

For normalized real Gaussian matrices the deterministic bounds give the
scale of the optimum. The spectral-radius and spectral-norm limits give
bounds of `(1 - ε) * σ` and `(2 + ε) * σ` with probability tending to one.
Those limit inputs are due to Rider and Sinclair (arXiv:1209.6085) and
Yin, Bai, and Krishnaiah (doi:10.1007/BF00353874).
-/

open Matrix Filter Set
open scoped BigOperators Topology

namespace OMA.S_mo_203964

noncomputable section

variable {ι : Type*} [Fintype ι]

def energy (v : ι → ℝ) : ℝ := ∑ i, (v i) ^ 2

def activated (v : ι → ℝ) : ι → ℝ := fun i => Real.tanh (v i)

def GainBound (J K : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v, energy (K *ᵥ (J *ᵥ activated v)) ≤ r ^ 2 * energy (K *ᵥ v)

def LinearGainBound (J K : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ v, energy (K *ᵥ (J *ᵥ v)) ≤ r ^ 2 * energy (K *ᵥ v)

def feasibleGains (J : Matrix ι ι ℝ) : Set ℝ :=
  {r | ∃ K : Matrix ι ι ℝ, Function.Injective K.mulVec ∧ GainBound J K r}

def optimumGain (J : Matrix ι ι ℝ) : ℝ := sInf (feasibleGains J)

/-- The ratio of Euclidean lengths used in the question. -/
def gainRatio (J K : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  Real.sqrt (energy (K *ᵥ (J *ᵥ activated v))) / Real.sqrt (energy (K *ᵥ v))

def nilpotentExample : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; 4, -2]

def lineVector : Fin 2 → ℝ := ![1, 2]

def nilpotentGainLower : ℝ := (27 / 85) / Real.log 2

theorem main :
    (∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ),
      (feasibleGains J).Nonempty ∧
      (∀ (K : Matrix ι ι ℝ) (r : ℝ), Function.Injective K.mulVec →
        (GainBound J K r ↔ 0 ≤ r ∧ ∀ v ≠ 0, gainRatio J K v ≤ r)) ∧
      (∀ (lam : ℂ) (u : ι → ℂ), u ≠ 0 → (J.map Complex.ofReal) *ᵥ u = lam • u →
        ‖lam‖ ≤ optimumGain J) ∧
      (∀ r : ℝ, 0 ≤ r → (∀ v, energy (J *ᵥ v) ≤ r ^ 2 * energy v) → optimumGain J ≤ r) ∧
      ∀ c : ℝ, 0 < c → optimumGain (c • J) = c * optimumGain J) ∧
    nilpotentExample * nilpotentExample = 0 ∧ 0 < nilpotentGainLower ∧
      nilpotentGainLower ≤ optimumGain nilpotentExample := by
  sorry

end

end OMA.S_mo_203964
