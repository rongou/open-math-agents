import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Stable smooth isotopy of topologically isotopic 4-manifold diffeomorphisms

Orson, Powell and Randal-Williams, abstract and Question 1.1,
https://arxiv.org/abs/2507.16984. The abstract asks for existence of a
counterexample to stable smooth isotopy, with one diffeomorphism normalized
to the identity. The connected sums with copies of S² × S² are made in a
ball fixed by an isotopic smooth representative, as in the introduction.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2507_16984

open Set
open scoped Manifold ContDiff

noncomputable section

universe u

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := ModelProd E2 E2
abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev Summand := S2 × S2
abbrev I4 := (𝓘(ℝ, E2)).prod (𝓘(ℝ, E2))

variable {X : Type u} [TopologicalSpace X] [ChartedSpace E4 X]

abbrev SelfDiffeomorph (X : Type u) [TopologicalSpace X] [ChartedSpace E4 X] :=
  X ≃ₘ⟮I4, I4⟯ X

def TopologicallyIsotopicToId (f : SelfDiffeomorph X) : Prop :=
  ∃ H : ℝ → X ≃ₜ X,
    H 0 = Homeomorph.refl X ∧ H 1 = f.toHomeomorph ∧
    ContinuousOn (fun p : ℝ × X => H p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × X => (H p.1).symm p.2) (Icc 0 1 ×ˢ univ)

def SmoothlyIsotopic (f g : SelfDiffeomorph X) : Prop :=
  ∃ H : ℝ → SelfDiffeomorph X,
    H 0 = f ∧ H 1 = g ∧
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I4) I4 ∞
      (fun p : ℝ × X => H p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I4) I4 ∞
      (fun p : ℝ × X => (H p.1).symm p.2) (Icc 0 1 ×ˢ univ)

def radiusSquared (x : E4) : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

/-- Smooth coordinates on a round ball of radius two. -/
structure BallChart (X : Type u) [TopologicalSpace X] [ChartedSpace E4 X] where
  chart : OpenPartialHomeomorph E4 X
  source_eq : chart.source = {x | radiusSquared x < 4}
  smooth : ContMDiffOn I4 I4 ∞ chart chart.source
  smooth_inv : ContMDiffOn I4 I4 ∞ chart.symm chart.target

def deletedBall (B : BallChart X) : Set X := B.chart '' {x | radiusSquared x ≤ 1 / 4}

def inversion (x : E4) : E4 :=
  ((radiusSquared x)⁻¹ • x.1, (radiusSquared x)⁻¹ • x.2)

/-- A chart of the stabilized manifold for each of its punctured pieces.
The domains cover the glued manifold and the prescribed overlaps determine
the gluing completely. Inversion interchanges radii 1/2 and 2. -/
structure ConnectedSumCharts {Y : Type u} [TopologicalSpace Y] [ChartedSpace E4 Y]
    {n : ℕ} (balls : Fin n → BallChart X) (summandBalls : Fin n → BallChart Summand) where
  original : OpenPartialHomeomorph X Y
  piece : Fin n → OpenPartialHomeomorph Summand Y
  original_source : original.source = (⋃ i, deletedBall (balls i))ᶜ
  piece_source : ∀ i, (piece i).source = (deletedBall (summandBalls i))ᶜ
  smooth_original : ContMDiffOn I4 I4 ∞ original original.source
  smooth_original_inv : ContMDiffOn I4 I4 ∞ original.symm original.target
  smooth_piece : ∀ i, ContMDiffOn I4 I4 ∞ (piece i) (piece i).source
  smooth_piece_inv : ∀ i, ContMDiffOn I4 I4 ∞ (piece i).symm (piece i).target
  piece_disjoint : Pairwise (fun i j => Disjoint (piece i).target (piece j).target)
  cover : original.target ∪ (⋃ i, (piece i).target) = univ
  overlap : ∀ i, ∀ x ∈ original.source, ∀ y ∈ (piece i).source,
    original x = piece i y ↔
      ∃ v : E4, 1 / 4 < radiusSquared v ∧ radiusSquared v < 4 ∧
        x = (balls i).chart v ∧ y = (summandBalls i).chart (inversion v)

/-- Stabilizations are obtained from an isotopic representative fixing a
ball, and extended by the identity on each inserted piece. -/
def StablySmoothlyIsotopicToId (f : SelfDiffeomorph X) : Prop :=
  SmoothlyIsotopic f (Diffeomorph.refl I4 X ∞) ∨
  ∃ (n : ℕ) (B : BallChart X) (balls : Fin n → BallChart X)
    (summandBalls : Fin n → BallChart Summand) (g : SelfDiffeomorph X),
    0 < n ∧
    (∀ i, (balls i).chart.target ⊆ B.chart.target) ∧
    Pairwise (fun i j => Disjoint (balls i).chart.target (balls j).chart.target) ∧
    SmoothlyIsotopic f g ∧ (∀ x ∈ B.chart.target, g x = x) ∧
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace E4 Y),
      T2Space Y ∧ SecondCountableTopology Y ∧ CompactSpace Y ∧ IsManifold I4 ∞ Y ∧
      ∃ (charts : ConnectedSumCharts (Y := Y) balls summandBalls) (G : SelfDiffeomorph Y),
        (∀ x ∈ charts.original.source,
          g x ∈ charts.original.source ∧ G (charts.original x) = charts.original (g x)) ∧
        (∀ i, ∀ y ∈ (charts.piece i).source, G (charts.piece i y) = charts.piece i y) ∧
        SmoothlyIsotopic G (Diffeomorph.refl I4 Y ∞)

/-- The existential form of the open question in the abstract. -/
theorem main :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace E4 X),
      T2Space X ∧ SecondCountableTopology X ∧ CompactSpace X ∧ IsManifold I4 ∞ X ∧
      ∃ f : SelfDiffeomorph X,
        TopologicallyIsotopicToId f ∧ ¬StablySmoothlyIsotopicToId f := by
  sorry

end

end OMA.S_arxiv_2507_16984
