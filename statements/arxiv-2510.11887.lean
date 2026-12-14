import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Norm inflation for the Gabitov–Turitsyn equation

Matthew Kowalski, *On ill-posedness for the Gabitov–Turitsyn equation*,
Section 1.2 and Definition 1.3, https://arxiv.org/html/2510.11887#S1.SS2.
The equation uses the fixed averaging interval [0, 1]. We pair the Duhamel
identity of Section 3.1 with Schwartz test functions. The two norm
inequalities use the homogeneous weights displayed in Definition 1.3,
with the squared norms written as extended nonnegative integrals.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2510_11887

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev L2 (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))

def fourier {d : ℕ} (f : L2 d) : L2 d :=
  Lp.fourierTransformₗᵢ (Space d) ℂ f

/-- The symbol of `|∇|` with Mathlib's Fourier phase. -/
def frequency {d : ℕ} (ξ : Space d) : ℝ :=
  2 * Real.pi * ‖ξ‖

/-- The Schrödinger group is the unit-modulus Fourier multiplier for
`exp(i t Δ)`. Its action is determined on every L² equivalence class. -/
def IsSchrodingerGroup {d : ℕ} (P : ℝ → L2 d → L2 d) : Prop :=
  ∀ (t : ℝ) (f : L2 d), ∀ᵐ ξ ∂(volume : Measure (Space d)),
    fourier (P t f) ξ =
      Complex.exp (-(t * frequency ξ ^ 2 : ℝ) * Complex.I) * fourier f ξ

def homogeneousSobolevNormSq {d : ℕ} (s : ℝ) (f : L2 d) : ENNReal :=
  ∫⁻ ξ : Space d, ENNReal.ofReal (frequency ξ ^ (2 * s) * ‖fourier f ξ‖ ^ 2)

def HasSmoothRepresentative {d : ℕ} (u₀ : L2 d) : Prop :=
  ∃ f : Space d → ℂ, ContDiff ℝ ∞ f ∧ f =ᵐ[(volume : Measure (Space d))] u₀

/-- Continuity in the local well-posedness space of Section 3.1 for L² data. -/
def ContinuousInSobolevOn {d : ℕ} (regularity : ℝ) (u : ℝ → L2 d)
    (times : Set ℝ) : Prop :=
  ContinuousOn u times ∧ ∀ t ∈ times,
    homogeneousSobolevNormSq regularity (u t) < ⊤ ∧
    Tendsto (fun r => homogeneousSobolevNormSq regularity (u r - u t))
      (𝓝[times] t) (𝓝 0)

/-- Unitarity moves the outer propagator in Duhamel's formula onto the test
function, with the opposite time parameter. -/
def nonlinearIntegrand {d : ℕ} (P : ℝ → L2 d → L2 d) (p : ℕ) (γ : ℝ)
    (u : ℝ → L2 d) (test : SchwartzMap (Space d) ℂ) (t r σ : ℝ)
    (x : Space d) : ℂ :=
  let v := P σ (u r) x
  let w := P (σ - γ * (t - r)) (test.toLp 2) x
  (‖v‖ ^ p : ℝ) * v * star w

def Solves {d : ℕ} (P : ℝ → L2 d → L2 d) (p : ℕ) (γ radius : ℝ)
    (u₀ : L2 d) (u : ℝ → L2 d) : Prop :=
  let times := Ioo (-radius) radius
  u 0 = u₀ ∧ ContinuousInSobolevOn (max ((d : ℝ) / 2 - 2 / (p : ℝ)) 0) u times ∧
  ∀ t ∈ times, ∀ test : SchwartzMap (Space d) ℂ,
    let g := nonlinearIntegrand P p γ u test t
    let average := fun r => ∫ σ in (0 : ℝ)..1, ∫ x : Space d, g r σ x
    (∀ᵐ r ∂volume.restrict (uIcc (0 : ℝ) t),
      (∀ᵐ σ ∂volume.restrict (Icc (0 : ℝ) 1), Integrable (g r σ)) ∧
        IntervalIntegrable (fun σ => ∫ x : Space d, g r σ x) volume 0 1) ∧
    IntervalIntegrable average volume 0 t ∧
    inner ℂ (test.toLp 2) (u t) =
      inner ℂ (test.toLp 2) (P (γ * t) u₀) + Complex.I * (∫ r in (0 : ℝ)..t, average r)

theorem main :
    ∀ (d p : ℕ), 0 < d → 2 ≤ p → Even p →
    ∀ (γ s : ℝ), γ ≠ 0 → s < (d : ℝ) / 2 - 4 / (p : ℝ) →
    ∀ P : ℝ → L2 d → L2 d, IsSchrodingerGroup P →
    ∀ ε : ℝ, 0 < ε →
      ∃ (radius t : ℝ) (u₀ : L2 d) (u : ℝ → L2 d),
      0 < radius ∧ t ∈ Ioo (-radius) radius ∧ |t| < ε ∧
      HasSmoothRepresentative u₀ ∧ Solves P p γ radius u₀ u ∧
      homogeneousSobolevNormSq s u₀ < ENNReal.ofReal (ε ^ 2) ∧
      ENNReal.ofReal (ε⁻¹ ^ 2) < homogeneousSobolevNormSq s (u t) := by
  sorry

end

end OMA.S_arxiv_2510_11887
