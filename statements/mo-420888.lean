import Mathlib

/-!
# A log cut off function

Source: https://mathoverflow.net/questions/420888 (Math604)
Credit: @Eloitor

The question concerns the borderline dimension N − 2. The cutoff rises from
zero to one between distances ε² and ε. In the two normal directions its
Dirichlet energy involves the integral of 1 / (r log²(1/ε)) over that interval.
See also Evans and Gariepy, Measure Theory and Fine Properties of Functions,
§4.7.2, on capacity and Hausdorff dimension, as suggested in the comments.

We take Γ relatively closed in Ω so that the PDE holds on an open set.
The cutoff estimate is local if Γ accumulates at the boundary. It applies
to K = closure Ω when Γ is compact. We interpret zero boundary values
classically and impose no continuity or prescribed values on Γ.
-/

namespace OMA.S_mo_420888

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal Topology

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

variable {N : ℕ}

/-- Local smooth defining functions for the boundary, with Ω on the negative side. -/
def SmoothBoundedDomain (Ω : Set (E N)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ (U : Set (E N)) (ρ : E N → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0

/-- An embedded smooth submanifold of codimension two is locally a regular
zero set of two real functions. -/
def SmoothCodimTwo (Γ : Set (E N)) : Prop :=
  ∀ x ∈ Γ, ∃ (U : Set (E N)) (F : E N → E 2),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ Function.Surjective (fderiv ℝ F x) ∧
    ∀ y ∈ U, y ∈ Γ ↔ F y = 0

/-- The logarithmic interpolation for 0 < ε < 1. -/
noncomputable def logCutoff (Γ : Set (E N)) (ε : ℝ) (x : E N) : ℝ :=
  let r := Metric.infDist x Γ
  if Γ = ∅ then 1
  else if r ≤ ε ^ 2 then 0
  else if ε ≤ r then 1
  else Real.log (r / ε ^ 2) / Real.log (1 / ε)

/-- The cutoff tends to one off Γ and its squared gradient has vanishing
integral on each compact region avoiding boundary accumulation points of Γ. -/
def CutoffEstimate (Ω Γ : Set (E N)) : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ L, LipschitzWith L (logCutoff Γ ε)) ∧
  (∀ x ∈ Ω \ Γ, Tendsto (fun ε => logCutoff Γ ε x) (𝓝[>] 0) (𝓝 1)) ∧
  ∀ K : Set (E N), IsCompact K → K ⊆ closure Ω → K ∩ closure Γ ⊆ Γ →
    Tendsto (fun ε => ∫⁻ x in K, ‖gradient (logCutoff Γ ε) x‖ₑ ^ (2 : ℕ))
      (𝓝[>] 0) (𝓝 0)

theorem main : ∀ N : ℕ, 2 ≤ N → ∀ Ω Γ : Set (E N),
    SmoothBoundedDomain Ω → Γ ⊆ Ω → IsOpen (Ω \ Γ) → SmoothCodimTwo Γ →
    CutoffEstimate Ω Γ ∧
    ∀ w : E N → ℝ, InnerProductSpace.HarmonicOnNhd w (Ω \ Γ) →
      Bornology.IsBounded (w '' (Ω \ Γ)) → ContinuousOn w (closure Ω \ Γ) →
      (∀ x ∈ frontier Ω, w x = 0) → ∀ x ∈ Ω \ Γ, w x = 0 := by
  sorry

end OMA.S_mo_420888

