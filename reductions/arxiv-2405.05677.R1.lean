import OMAStatements.S_arxiv_2405_05677

/-!
# Reduction of arxiv-2405.05677 (stable spheres as scaling limits of large-face quadrangulations)

The target asks for a scaling constant κ > 0 such that the κ-scaled sphere quotient of the
α-stable snake (1 < α < 2) is almost surely homeomorphic to the 2-sphere, and is the
Gromov–Hausdorff–Prokhorov limit (tested against the test functions) of Boltzmann
quadrangulations with large faces.

The two claims are of different natures and are split:

* H1 (the scaling limit, which also fixes κ): there is κ > 0 such that, for every realisation of
  the discrete maps, the expectations of test functions converge to those of the κ-scaled
  stable sphere.
* H2 (topology of the stable sphere): for every κ > 0, the κ-scaled sphere quotient of the
  stable snake is almost surely homeomorphic to S². Since κ only rescales the metric
  (dist (π s) (π t) = κ · D(s, t)), this is a statement about the stable sphere itself.

The main theorem takes κ from H1 and applies H2 to it.
-/

namespace OMA.R_arxiv_2405_05677_R1

open Filter Set MeasureTheory ProbabilityTheory OMA.S_arxiv_2405_05677
open scoped BigOperators Classical ENNReal NNReal Topology

/-- Convergence of large-face quadrangulations to the κ-scaled stable sphere, for some κ. -/
def H1 : Prop :=
  ∀ (α : ℝ), 1 < α → α < 2 →
    ∀ (μ : ℕ → ℝ), IsOffspringLaw α μ →
    ∀ (p0 : ℝ), 0 ≤ p0 → p0 < 1 →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile), IsStableSnake P α X H Z →
          ∀ (limit : Ω → RootedSpace), (∀ᵐ ω ∂P, IsSphereQuotient κ (H ω) (Z ω) (limit ω)) →
            (∀ f : RootedSpace → ℝ, IsTest f → AEMeasurable (f ∘ limit) P) →
            ∀ Q : (n : ℕ) → DiscreteCode n → RootedSpace,
              (∀ n ≥ 2, ∀ D : DiscreteCode n, 0 < sampleWeight μ p0 D →
                CVSRealization α D (Q n D)) →
              ∀ f : RootedSpace → ℝ, IsTest f →
                Tendsto (quadExpectation μ p0 Q f)
                  (atTop ⊓ 𝓟 {n | 2 ≤ n ∧ 0 < sampleMass μ p0 n})
                  (𝓝 (∫ ω, f (limit ω) ∂P))

/-- The stable sphere, at any positive scale, is almost surely a topological 2-sphere. -/
def H2 : Prop :=
  ∀ (α : ℝ), 1 < α → α < 2 → ∀ κ : ℝ, 0 < κ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → Ω → ℝ) (H Z : Ω → Profile), IsStableSnake P α X H Z →
      ∀ (limit : Ω → RootedSpace), (∀ᵐ ω ∂P, IsSphereQuotient κ (H ω) (Z ω) (limit ω)) →
        ∀ᵐ ω ∂P,
          Nonempty ((limit ω).carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_05677.main := by
  intro h1 h2 α hα1 hα2 μ hμ p0 hp0 hp1
  obtain ⟨κ, hκ, hconv⟩ := h1 α hα1 hα2 μ hμ p0 hp0 hp1
  refine ⟨κ, hκ, ?_⟩
  intro Ω _ P _ X H Z hS limit hQ hM
  exact ⟨h2 α hα1 hα2 κ hκ Ω P X H Z hS limit hQ, hconv Ω P X H Z hS limit hQ hM⟩

end OMA.R_arxiv_2405_05677_R1
