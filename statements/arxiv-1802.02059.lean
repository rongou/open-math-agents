import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order

/-!
# Almost Gibbsianness of the Schonmann projection

Source: Stein Andreas Bethuelsen and Diana Conache, *One-sided continuity
properties for the Schonmann projection*, the open question in the
introduction and Definition 2.1, https://arxiv.org/pdf/1802.02059.

The law is the horizontal-axis projection of the two-dimensional zero-field
Ising plus phase, defined by the finite-box weak limit in (2.2). The
definition below uses the equivalent convergence of cylinder probabilities,
since cylinders are clopen in the product topology.

Definition 2.1 uses a normalized single-site conditional distribution
given all sites other than the origin. For the binary spins, the probability
of a plus spin determines both conditional probabilities. Its integral over
each exterior event determines the conditional version, and almost sure
continuity is taken in the product topology of the exterior.
-/

namespace OMA.S_arxiv_1802_02059

open Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

abbrev Site := ℤ × ℤ
abbrev LineConfiguration := ℤ → Bool
abbrev ExteriorConfiguration := {i : ℤ // i ≠ 0} → Bool

def box (n : ℕ) : Finset Site :=
  (Finset.Icc (-(n : ℤ)) n).product (Finset.Icc (-(n : ℤ)) n)

abbrev BoxConfiguration (n : ℕ) := ↥(box n) → Bool

def withPlusBoundary {n : ℕ} (σ : BoxConfiguration n) (x : Site) : Bool :=
  if hx : x ∈ box n then σ ⟨x, hx⟩ else true

def spinValue (b : Bool) : ℝ :=
  if b then 1 else -1

def positiveSteps : Finset Site := {(1, 0), (0, 1)}

/-- Each nearest-neighbor bond touching the box occurs once, oriented
in one of the two positive coordinate directions. -/
def boltzmannWeight {n : ℕ} (β : ℝ) (σ : BoxConfiguration n) : ℝ :=
  Real.exp (β * ∑ x ∈ box (n + 1), ∑ e ∈ positiveSteps,
    if x ∈ box n ∨ x + e ∈ box n then
      spinValue (withPlusBoundary σ x) * spinValue (withPlusBoundary σ (x + e))
    else 0)

def lineCylinder (A : Finset ℤ) (η : LineConfiguration) : Set LineConfiguration :=
  {σ | ∀ j ∈ A, σ j = η j}

def boxCylinderProbability (β : ℝ) (n : ℕ) (A : Finset ℤ) (η : LineConfiguration) : ℝ := by
  classical
  exact (∑ σ : BoxConfiguration n,
    if (fun j => withPlusBoundary σ (j, 0)) ∈ lineCylinder A η then boltzmannWeight β σ
    else 0) / (∑ σ : BoxConfiguration n, boltzmannWeight β σ)

def exterior (σ : LineConfiguration) : ExteriorConfiguration :=
  fun i => σ i.1

theorem main :
    ∀ (β : ℝ), Real.log (1 + Real.sqrt 2) / 2 < β →
      ∀ (ν : Measure LineConfiguration) [IsProbabilityMeasure ν],
        (∀ (A : Finset ℤ) (η : LineConfiguration),
          Tendsto (fun n => boxCylinderProbability β n A η) atTop
            (𝓝 (ν (lineCylinder A η)).toReal)) →
        ∃ γ : ExteriorConfiguration → ℝ,
          Measurable γ ∧ (∀ η, 0 < γ η ∧ γ η < 1) ∧
          (∀ D : Set ExteriorConfiguration, MeasurableSet D →
            (∫ σ in exterior ⁻¹' D, γ (exterior σ) ∂ν) =
              (ν ((exterior ⁻¹' D) ∩ {σ | σ 0 = true})).toReal) ∧
          (∀ᵐ σ ∂ν, ContinuousAt γ (exterior σ)) := by
  sorry

end

end OMA.S_arxiv_1802_02059
