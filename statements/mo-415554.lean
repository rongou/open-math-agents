import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Mixed-dimension "multufolds" versus locally constant dimension of differentiable manifolds

Source: https://mathoverflow.net/questions/415554
Credit: @yhay81

The question proposes a mixed-dimension generalization of differentiable
manifolds ("multufolds") where charts map open neighborhoods homeomorphically
onto arbitrary (not necessarily open) subsets of `ℝ^n` (`n` allowed to vary),
with transition maps extending to smooth (`C^∞`) maps between open supersets.
As pointed out in the comments:
1. Under this arbitrary-subset chart definition, every subset `S ⊆ ℝ^n` is
   already a multufold (via a single identity chart).
2. By contrast, if charts map open neighborhoods homeomorphically onto open
   subsets of `ℝ^n` with differentiable (`C^1`) transition maps (as in
   variable-dimension manifolds), then overlapping charts must have the same
   dimension (by the chain rule and invariance of vector space dimension), so
   the dimension is locally constant and therefore constant on every connected
   space (preventing a 1D wire from smoothly meeting a 3D ball).

We formalize both structures (`MultufoldAtlas` and `OpenChartAtlas`) and prove
both statements.
-/

open Topology

namespace OMA.S_mo_415554

/-- A chart in a mixed-dimension multufold: an open set `source ⊆ X`
homeomorphic to an arbitrary subset `target ⊆ ℝ^dim`. -/
structure MultufoldChart (X : Type) [TopologicalSpace X] where
  dim : ℕ
  source : Set X
  isOpen_source : IsOpen source
  target : Set (Fin dim → ℝ)
  toHomeomorph : source ≃ₜ target

/-- A smooth multufold atlas on `X`: a covering family of `MultufoldChart`s
whose transitions extend to `C^∞` maps on open supersets. -/
structure MultufoldAtlas (X : Type) [TopologicalSpace X] where
  ι : Type
  chart : ι → MultufoldChart X
  covers : ∀ x : X, ∃ i : ι, x ∈ (chart i).source
  smooth_transition : ∀ i j : ι,
    ∃ (A : Set (Fin (chart i).dim → ℝ)) (B : Set (Fin (chart j).dim → ℝ))
      (F : (Fin (chart i).dim → ℝ) → (Fin (chart j).dim → ℝ)),
      IsOpen A ∧ IsOpen B ∧
      ContDiffOn ℝ ⊤ F A ∧
      ∀ (x : X) (hi : x ∈ (chart i).source) (hj : x ∈ (chart j).source),
        ((chart i).toHomeomorph ⟨x, hi⟩).1 ∈ A ∧
        F ((chart i).toHomeomorph ⟨x, hi⟩).1 = ((chart j).toHomeomorph ⟨x, hj⟩).1 ∧
        ((chart j).toHomeomorph ⟨x, hj⟩).1 ∈ B

/-- An open-chart differentiable atlas with possibly varying dimensions: charts
map open neighborhoods homeomorphically onto open subsets of `ℝ^dim`, with
differentiable transition maps on overlaps. -/
structure OpenChartAtlas (X : Type) [TopologicalSpace X] where
  ι : Type
  chart : ι → MultufoldChart X
  isOpen_target : ∀ i : ι, IsOpen (chart i).target
  covers : ∀ x : X, ∃ i : ι, x ∈ (chart i).source
  diff_transition : ∀ i j : ι,
    ∃ (F : (Fin (chart i).dim → ℝ) → (Fin (chart j).dim → ℝ)),
      ∀ (x : X) (hi : x ∈ (chart i).source) (hj : x ∈ (chart j).source),
        DifferentiableAt ℝ F ((chart i).toHomeomorph ⟨x, hi⟩).1 ∧
        (∀ (y : X) (hyi : y ∈ (chart i).source) (hyj : y ∈ (chart j).source),
          F ((chart i).toHomeomorph ⟨y, hyi⟩).1 = ((chart j).toHomeomorph ⟨y, hyj⟩).1)

theorem main :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)), Nonempty (MultufoldAtlas S)) ∧
    (∀ (X : Type) [TopologicalSpace X] (A : OpenChartAtlas X),
      (∀ (i j : A.ι) (x : X),
        x ∈ (A.chart i).source → x ∈ (A.chart j).source →
        (A.chart i).dim = (A.chart j).dim) ∧
      (∀ [ConnectedSpace X] (i j : A.ι),
        (A.chart i).source.Nonempty → (A.chart j).source.Nonempty →
        (A.chart i).dim = (A.chart j).dim)) := by
  sorry

end OMA.S_mo_415554
