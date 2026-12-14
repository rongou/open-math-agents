import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Microlocal convergence of holomorphic boundary values on a tube

Source: https://mathoverflow.net/questions/360043
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The comparison cone for the distribution seminorms is the actual smooth
wave front set of the boundary value. Convergence is taken within every
proper subcone of the tube direction cone.
-/

namespace OMA.S_mo_360043

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap InnerProductSpace Topology

noncomputable section

abbrev RealSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev ComplexSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

def tubePoint {n : ℕ} (x y : RealSpace n) : ComplexSpace n :=
  WithLp.toLp 2 (fun j => (x j : ℂ) + Complex.I * (y j : ℂ))

def tube {n : ℕ} (C : Set (RealSpace n)) : Set (ComplexSpace n) :=
  {z | WithLp.toLp 2 (fun j => (z j).im) ∈ C}

def RadialCone {n : ℕ} (C : Set (RealSpace n)) : Prop :=
  ∀ x ∈ C, ∀ r : ℝ, 0 < r → r • x ∈ C

/-- A proper subcone has all its limiting unit directions inside the tube cone. -/
def ProperSubcone {n : ℕ} (D C : Set (RealSpace n)) : Prop :=
  RadialCone D ∧ D ⊆ C ∧ closure {y ∈ D | ‖y‖ = 1} ⊆ C

def fourierPhase {n : ℕ} (ξ x : RealSpace n) : ℂ :=
  Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, x⟫_ℝ : ℂ))

def modulatedTest {n : ℕ} (φ : 𝓢(RealSpace n, ℂ)) (hφ : HasCompactSupport φ)
    (ξ : RealSpace n) : 𝓢(RealSpace n, ℂ) := by
  have hcompact : HasCompactSupport ((φ : RealSpace n → ℂ) * fourierPhase ξ) :=
    hφ.mul_right
  refine hcompact.toSchwartzMap (φ.smooth'.mul ?_)
  unfold fourierPhase
  have hs : ContDiff ℝ ∞ (fun x : RealSpace n => ⟪ξ, x⟫_ℝ) :=
    ContDiff.inner ℝ contDiff_const contDiff_id
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hs)).cexp

def localizedFourier {n : ℕ} (u : TemperedDistribution (RealSpace n) ℂ)
    (φ : 𝓢(RealSpace n, ℂ)) (hφ : HasCompactSupport φ) (ξ : RealSpace n) : ℂ :=
  u (modulatedTest φ hφ ξ)

def RegularAt {n : ℕ} (u : TemperedDistribution (RealSpace n) ℂ)
    (x ξ : RealSpace n) : Prop :=
  ∃ (φ : 𝓢(RealSpace n, ℂ)) (hφ : HasCompactSupport φ) (V : Set (RealSpace n)),
    (∀ᶠ t in 𝓝 x, φ t = 1) ∧ ξ ∈ V ∧ IsOpen V ∧ RadialCone V ∧ 0 ∉ V ∧
    ∀ N : ℕ, ∃ M : ℝ, ∀ η ∈ V,
      (1 + ‖η‖) ^ N * ‖localizedFourier u φ hφ η‖ ≤ M

def waveFront {n : ℕ} (u : TemperedDistribution (RealSpace n) ℂ) :
    Set (RealSpace n × RealSpace n) :=
  {p | p.2 ≠ 0 ∧ ¬ RegularAt u p.1 p.2}

def boundaryPairing {n : ℕ} (f : ComplexSpace n → ℂ) (y : RealSpace n)
    (φ : 𝓢(RealSpace n, ℂ)) : ℂ :=
  ∫ x : RealSpace n, f (tubePoint x y) * φ x

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (C : Set (RealSpace n)) (f : ComplexSpace n → ℂ) (k : ℕ),
      C.Nonempty → IsOpen C → Convex ℝ C → RadialCone C → AnalyticOnNhd ℂ f (tube C) →
      (∀ x y, y ∈ C → y ≠ 0 → ‖f (tubePoint x y)‖ ≤ 1 / ‖y‖ ^ k) →
      ∃ u : TemperedDistribution (RealSpace n) ℂ,
        ∀ D : Set (RealSpace n), ProperSubcone D C →
          let approach := 𝓝[D \ {0}] (0 : RealSpace n)
          (∀ φ : 𝓢(RealSpace n, ℂ),
            Tendsto (fun y => boundaryPairing f y φ) approach (𝓝 (u φ))) ∧
          ∀ (φ : 𝓢(RealSpace n, ℂ)) (hφ : HasCompactSupport φ)
            (V : Set (RealSpace n)),
            RadialCone V → IsClosed (V ∪ {0}) → 0 ∉ V →
            Disjoint (tsupport φ ×ˢ V) (waveFront u) →
            ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ y in approach, ∀ ξ ∈ V,
              (1 + ‖ξ‖) ^ N *
                ‖boundaryPairing f y (modulatedTest φ hφ ξ) - localizedFourier u φ hφ ξ‖ ≤ ε := by
  sorry

end

end OMA.S_mo_360043
