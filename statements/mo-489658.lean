import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Poincaré constant of a domain with a shrinking hole

Source: https://mathoverflow.net/questions/489658
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

This states the requested asymptotic lower bound. We use the finite-volume
setting in which the closed scaled hole lies in the outer domain for
sufficiently small positive scales. The zero inner Dirichlet condition is
understood in the Sobolev sense by zero extension through the hole.
Newtonian capacity is defined by the Dirichlet energy of compactly
supported smooth test functions dominating one on the closed hole.
-/

namespace OMA.S_mo_489658

open Filter MeasureTheory
open scoped Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The homothetic copy of the hole at scale ε. -/
def scaledHole {n : ℕ} (ε : ℝ) (ω : Set (Space n)) : Set (Space n) :=
  (fun x => ε • x) '' ω

/-- The Newtonian capacity with the Dirichlet-energy normalization. -/
noncomputable def capacity {n : ℕ} (K : Set (Space n)) : ℝ :=
  sInf {r | ∃ φ : Space n → ℝ,
    ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ (∀ x ∈ K, 1 ≤ φ x) ∧
    r = ∫ x, ‖fderiv ℝ φ x‖ ^ 2}

/-- A weak gradient, tested against smooth functions supported inside the domain. -/
def IsWeakGradientOn {n : ℕ} (Ω : Set (Space n))
    (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin n,
      (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, (g x i) * φ x)

/-- The least Rayleigh quotient with the zero inner boundary condition. -/
noncomputable def poincareConstant {n : ℕ} (Ω K : Set (Space n)) : ℝ :=
  sInf {r | ∃ (u : Space n → ℝ) (g : Space n → Space n),
    MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
      IsWeakGradientOn Ω u g ∧ (u =ᵐ[volume.restrict K] fun _ => 0) ∧
      0 < (∫ x in Ω \ K, (u x) ^ 2) ∧
      r = (∫ x in Ω \ K, ‖g x‖ ^ 2) / (∫ x in Ω \ K, (u x) ^ 2)}

theorem main :
    ∀ (n : ℕ), 2 < n → ∀ (Ω ω : Set (Space n)),
      IsOpen Ω → IsConnected Ω → 0 ∈ Ω →
      IsOpen ω → IsConnected ω → 0 ∈ ω → volume Ω < ⊤ →
      (∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, closure (scaledHole ε ω) ⊆ Ω) →
      ∀ δ : ℝ, 0 < δ →
        ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
          capacity (closure ω) / (volume Ω).toReal - δ ≤
            poincareConstant Ω (scaledHole ε ω) / ε ^ (n - 2) := by
  sorry

end OMA.S_mo_489658
