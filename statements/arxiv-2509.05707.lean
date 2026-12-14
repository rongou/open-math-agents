import Mathlib

/-!
# Rigidity for compact hyperbolic complex manifolds

Source: Li, Rao and Wang, https://arxiv.org/abs/2509.05707, Conjecture 1.4.
Credit: @gearashi

The family is a proper surjective holomorphic submersion. A fiber is biholomorphic
to `H` precisely when it is the image of an injective holomorphic immersion of `H`:
compactness makes the immersion an embedding, and the fiber has the same dimension.
Brody's theorem characterizes compact Kobayashi-hyperbolic manifolds by constancy of
their entire curves. A compact connected Riemann surface is biholomorphic to the
projective line or an elliptic curve precisely when its underlying surface is a
two-sphere or a two-torus, by the classification of genus zero and one surfaces.
-/

namespace OMA.S_arxiv_2509_05707

open Set
open scoped Manifold ContDiff

abbrev Cn (n : ℕ) := Fin n → ℂ

def genusZeroOrOne (Y : Type*) [TopologicalSpace Y] : Prop :=
  Nonempty (Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    Nonempty (Y ≃ₜ (Metric.sphere (0 : ℂ) 1 × Metric.sphere (0 : ℂ) 1))

def hyperbolic {n : ℕ} (H : Type*) [TopologicalSpace H] [ChartedSpace (Cn n) H] : Prop :=
  ∀ f : ℂ → H, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Cn n) f → ∀ z, f z = f 0

def fiberLocus {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Cn (n + 1)) X] (π : X → Y) (H : Type*)
    [TopologicalSpace H] [ChartedSpace (Cn n) H] : Set Y :=
  {y | ∃ f : H → X, MDifferentiable 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn (n + 1)) f ∧
    Function.Injective f ∧
    (∀ h, Function.Injective (mfderiv 𝓘(ℂ, Cn n) 𝓘(ℂ, Cn (n + 1)) f h)) ∧
    range f = π ⁻¹' {y}}

theorem main : ∀ (n : ℕ) (X Y H : Type*)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Cn (n + 1)) X] [IsManifold 𝓘(ℂ, Cn (n + 1)) ω X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [TopologicalSpace H] [T2Space H] [CompactSpace H] [ConnectedSpace H]
    [ChartedSpace (Cn n) H] [IsManifold 𝓘(ℂ, Cn n) ω H]
    (π : X → Y) (hproper : IsProperMap π) (honto : Function.Surjective π)
    (hhol : MDifferentiable 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π)
    (hsub : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ, Cn (n + 1)) 𝓘(ℂ) π x))
    (hbase : genusZeroOrOne Y) (hhyp : hyperbolic (n := n) H),
    fiberLocus (n := n) π H = ∅ ∨ fiberLocus (n := n) π H = univ := by sorry

end OMA.S_arxiv_2509_05707
