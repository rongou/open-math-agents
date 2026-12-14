import Mathlib

open MeasureTheory Filter Topology
namespace OMA.S_mo_282719
noncomputable section

/-!
MathOverflow 282719, https://mathoverflow.net/questions/282719

Use homogeneous representatives ((x,y),z). A finite nonzero measure on
representatives gives the projective measure by pushforward. We allow every
such measure giving zero mass to z = 0, including spherical area on the
unit sphere. Functions on projective space are degree-zero functions, with
an immaterial value at the origin. Index pullbacks by the inverse matrix
itself, so every invertible affine substitution occurs.

We rule out even a bounded separating transform into square-integrable
sections intertwining the substitutions with strongly continuous irreducible
fibers. Only necessary properties are imposed. Neither unitarity, surjectivity,
nor the multiplication law on the fibers is needed. The second conclusion
rules out reconstruction even by an arbitrary map on sections modulo a.e.
equality, hence in particular by a Plancherel inversion integral.
-/

abbrev X := (ℝ × ℝ) × ℝ
abbrev G := {p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) //
  p.1.1.1 * p.1.2.2 - p.1.1.2 * p.1.2.1 ≠ 0}

def act (g : G) (x : X) : X :=
  ((g.val.1.1.1 * x.1.1 + g.val.1.1.2 * x.1.2 + g.val.2.1 * x.2,
    g.val.1.2.1 * x.1.1 + g.val.1.2.2 * x.1.2 + g.val.2.2 * x.2), x.2)

def ProjectiveL2 (μ : Measure X) (f : X → ℂ) : Prop :=
  (∀ (r : ℝ), r ≠ 0 → ∀ x, f (r • x) = f x) ∧ MemLp f 2 μ

def Irred {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : G → V →L[ℂ] V) : Prop :=
  (∀ v, Continuous (fun g => A g v)) ∧
  ∀ W : Submodule ℂ V, IsClosed (W : Set V) →
    (∀ g, ∀ v ∈ W, A g v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main :
    ∀ (μ : Measure X) [IsFiniteMeasure μ], μ ≠ 0 → (∀ᵐ x ∂μ, x.2 ≠ 0) →
    ∀ (I : Type) [MeasurableSpace I] (ν : Measure I)
    (V : I → Type) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
    (A : ∀ i, G → V i →L[ℂ] V i) (T : (X → ℂ) → ∀ i, V i) (C : ℝ),
    (∀ᵐ i ∂ν, Irred (A i)) →
    (∀ f, ProjectiveL2 μ f → Integrable (fun i => ‖T f i‖ ^ 2) ν ∧
      (∫ i, ‖T f i‖ ^ 2 ∂ν) ≤ C * ∫ x, ‖f x‖ ^ 2 ∂μ) →
    (∀ f h, ProjectiveL2 μ f → ProjectiveL2 μ h →
      ∀ᵐ i ∂ν, T (f - h) i = T f i - T h i) →
    (∀ g f, ProjectiveL2 μ f → ProjectiveL2 μ (f ∘ act g) →
      ∀ᵐ i ∂ν, T (f ∘ act g) i = A i g (T f i)) →
    (∀ᵐ i ∂ν, T (fun _ => 1) i = 0) ∧
    ¬ ∃ R : (∀ i, V i) → X → ℂ,
      (∀ u v, (∀ᵐ i ∂ν, u i = v i) → R u =ᵐ[μ] R v) ∧
      (∀ f, ProjectiveL2 μ f → R (T f) =ᵐ[μ] f) := by sorry

end
end OMA.S_mo_282719

