import Mathlib

/-!
# Weak contractibility of some infinite dimensional metric spaces

Source: https://mathoverflow.net/questions/275492 (Sebastien Palcoux)
Credit: @Eloitor

We state the affirmative conjecture, including the rigidity hypothesis added
after https://mathoverflow.net/questions/142529. Index i denotes stage n = i + 1.
An unbounded discrete zero-skeleton could not be geodesic. The motivating
construction at https://math.stackexchange.com/questions/478588 starts its
geodesic spaces with the Cayley graph.

The types X i have their own metrics. The compatible injections j i identify
them with nested subsets of U, whose metric is the pointwise limit. Only U
is completed. No agreement of its topology with the CW topologies is assumed.
-/

namespace OMA.S_mo_275492

open Topology Set Filter
open Topology.RelCWComplex

universe u

/-- Lebesgue covering dimension at most n, by finite open refinements. -/
def dimLE (Y : Type u) [TopologicalSpace Y] (n : ℕ) : Prop :=
  ∀ 𝒰 : Set (Set Y), 𝒰.Finite → (∀ V ∈ 𝒰, IsOpen V) → ⋃₀ 𝒰 = univ →
    ∃ 𝒱 : Set (Set Y), 𝒱.Finite ∧ (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = univ ∧
      (∀ V ∈ 𝒱, ∃ W ∈ 𝒰, V ⊆ W) ∧
      ∀ y : Y, {V ∈ 𝒱 | y ∈ V}.ncard ≤ n + 1

/-- Footnote 3 concerns every neighbourhood with its subspace topology. -/
def constantLocalDim (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ x : X, ∀ V ∈ 𝓝 x, dimLE V n ∧ ∀ k < n, ¬ dimLE V k

section Cells

variable (X : Type u) [MetricSpace X] [CWComplex (univ : Set X)]

/-- Footnote 1. The characteristic maps restrict to embeddings of compact
closed balls in a Hausdorff space. -/
def regularCells : Prop :=
  ∀ r (a : cell (univ : Set X) r),
    InjOn (RelCWComplex.map r a) (Metric.closedBall 0 1)

/-- Footnote 2. At each boundary point there is another closed cell with
that point in its boundary. The source puts no dimension bound on this cell. -/
def boundaryless : Prop :=
  ∀ r (a : cell (univ : Set X) r), ∀ x ∈ cellFrontier r a,
    ∃ s : ℕ, ∃ b : cell (univ : Set X) s,
      closedCell s b ≠ closedCell r a ∧ x ∈ cellFrontier s b

/-- Footnote 4 counts immediate cofaces of each cell. -/
def finiteIncidence : Prop :=
  ∀ r (a : cell (univ : Set X) r),
    {b : cell (univ : Set X) (r + 1) | openCell r a ⊆ cellFrontier (r + 1) b}.Finite

/-- In footnote 5 the second neighbourhood is read as one of the second
cell. The source asks only for homeomorphic neighbourhoods, without any
requirement that the homeomorphism carry one cell to the other. -/
def uniformCells : Prop :=
  ∀ r (a b : cell (univ : Set X) r), ∃ V W : Set X,
    openCell r a ⊆ interior V ∧ openCell r b ⊆ interior W ∧ Nonempty (V ≃ₜ W)

end Cells

section Metrics

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- A minimizing geodesic parametrized at constant speed on the unit interval. -/
def segmentFromTo (x y : X) (γ : unitInterval → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s t, dist (γ s) (γ t) = dist s t * dist x y

/-- We read 'the geodesic paths' as all minimizing geodesics in the ambient stage. -/
def containsGeodesics (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ γ, segmentFromTo x y γ → range γ ⊆ S

def rigid (f : X → Y) : Prop :=
  ∀ S : Set X, IsConnected S → containsGeodesics S → containsGeodesics (f '' S) →
    ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = dist x y

/-- The constants may depend on the pair of consecutive stages. -/
def quasiIsometry (f : X → Y) : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
    (∀ x y, dist x y / A - B ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ A * dist x y + B) ∧
    ∀ y, ∃ x, dist (f x) y ≤ B

variable [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

/-- The inclusion identifies the CW structures up to dimension n. -/
def skeletonInclusion (n : ℕ) (f : X → Y) : Prop :=
  IsEmbedding f ∧ range f = (skeleton (univ : Set Y) n : Set Y) ∧
    ∀ r ≤ n, ∀ V : Set Y,
      (∃ a : cell (univ : Set X) r, f '' openCell r a = V) ↔
      (∃ b : cell (univ : Set Y) r, openCell r b = V)

def stage (n : ℕ) (X : Type u) [MetricSpace X] [CWComplex (univ : Set X)] : Prop :=
  CompleteSpace X ∧ (∀ x y : X, ∃ γ, segmentFromTo x y γ) ∧
    ¬ Bornology.IsBounded (univ : Set X) ∧
    regularCells X ∧ constantLocalDim X n ∧ finiteIncidence X ∧
    boundaryless X ∧ uniformCells X

/-- HomotopyGroup.Pi in degree zero records path components. -/
def nextStage (n : ℕ) (f : X → Y) : Prop :=
  skeletonInclusion n f ∧
    (∀ k ≤ n, ∀ y : Y, Subsingleton (HomotopyGroup.Pi k Y y)) ∧
    (∀ x y, dist (f x) (f y) ≤ dist x y) ∧ quasiIsometry f ∧ rigid f

end Metrics

/-- Every pair in the union occurs together at all sufficiently late stages.
The finitely many earlier values of the distance sequence are immaterial. -/
def metricUnion {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    {U : Type u} [MetricSpace U] (f : ∀ i, X i → X (i + 1)) (j : ∀ i, X i → U) : Prop :=
  (∀ i, Function.Injective (j i)) ∧ (∀ i x, j (i + 1) (f i x) = j i x) ∧
    (⋃ i, range (j i)) = univ ∧
    ∀ x y : U, ∃ d : ℕ → ℝ,
      (∀ i a b, j i a = x → j i b = y → d i = dist a b) ∧
      Tendsto d atTop (𝓝 (dist x y))

def weaklyContractible (Y : Type u) [TopologicalSpace Y] : Prop :=
  Nonempty Y ∧ ∀ k : ℕ, ∀ y : Y, Subsingleton (HomotopyGroup.Pi k Y y)

theorem main :
    ∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)] [∀ i, CWComplex (univ : Set (X i))]
      (f : ∀ i, X i → X (i + 1)) (U : Type u) [MetricSpace U] (j : ∀ i, X i → U),
      (∀ i, stage (i + 1) (X i)) →
      (∀ i, nextStage (i + 1) (f i)) →
      metricUnion f j → weaklyContractible (UniformSpace.Completion U) := by
  sorry

end OMA.S_mo_275492
