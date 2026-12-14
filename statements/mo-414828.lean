import Mathlib

/-!
# Boundary limits of the full gradient for the heat equation on general domains

Source: https://mathoverflow.net/questions/414828
Credit: @Eloitor

We state Theleb's conjectured regularity in the sense specified in the question.
The data are C¹ on the boundary. Their trace is prescribed only on the normal
boundary, while the limit of the total gradient is sought on the whole boundary.
-/

namespace OMA.S_mo_414828

open Filter Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev SpaceTime (n : ℕ) := WithLp 2 (ℝ × Space n)

variable {n : ℕ}

/-- Every open lower half-ball at a normal boundary point meets the complement. -/
def normalBoundary (Ω : Set (SpaceTime n)) : Set (SpaceTime n) :=
  {X ∈ frontier Ω | ∀ r : ℝ, 0 < r →
    ∃ Y : SpaceTime n, dist Y X < r ∧ Y.fst < X.fst ∧ Y ∉ Ω}

/-- Outward unit normal for a local description of the domain by ρ < 0. -/
noncomputable def unitNormal (ρ : SpaceTime n → ℝ) (X : SpaceTime n) : SpaceTime n :=
  ‖gradient ρ X‖⁻¹ • gradient ρ X

/-- Local regular C² defining functions with a uniform bound on the absolute
divergence of the unit normal, i.e. the sum of the principal curvatures.
Dividing by the fixed boundary dimension does not affect boundedness. -/
def HasC2BoundaryWithBoundedMeanCurvature (Ω : Set (SpaceTime n)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ frontier Ω, ∃ ρ : SpaceTime n → ℝ,
    ContDiffAt ℝ 2 ρ X ∧ ρ X = 0 ∧ gradient ρ X ≠ 0 ∧
    (∀ᶠ Y in 𝓝 X, Y ∈ Ω ↔ ρ Y < 0) ∧
    |LinearMap.trace ℝ (SpaceTime n) (fderiv ℝ (unitNormal ρ) X).toLinearMap| ≤ C

/-- The time derivative equals the Laplacian in the spatial variables alone. -/
def IsCaloricOn (u : SpaceTime n → ℝ) (Ω : Set (SpaceTime n)) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ ∀ X ∈ Ω,
    let slice := fun y : Space n => u (WithLp.toLp 2 (X.fst, y))
    ContDiffAt ℝ 2 slice X.snd ∧
      deriv (fun t : ℝ => u (WithLp.toLp 2 (t, X.snd))) X.fst =
        Laplacian.laplacian slice X.snd

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (Ω : Set (SpaceTime n)),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      (∀ X ∈ Ω, 0 < X.fst) → HasC2BoundaryWithBoundedMeanCurvature Ω →
      ∀ (φ u : SpaceTime n → ℝ), ContDiffOn ℝ 1 φ (frontier Ω) →
        IsCaloricOn u Ω →
        (∀ X ∈ normalBoundary Ω, Tendsto u (𝓝[Ω] X) (𝓝 (φ X))) →
        ∀ X ∈ frontier Ω, ∃ v : SpaceTime n, Tendsto (gradient u) (𝓝[Ω] X) (𝓝 v) := by
  sorry

end OMA.S_mo_414828

