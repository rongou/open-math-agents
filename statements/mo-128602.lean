import Mathlib

/-!
# The maximum tree distance to a Delaunay neighbor

Source: https://mathoverflow.net/questions/128602
Credit: @lozeio. Earlier project note #772250 by @davidNbreslauer gives a local
detour example. The question asks for the supremum over all Delaunay neighbors
of a sample point and whether the limiting planar hop count has a finite
moment above order two.

The finite law below is the product of uniform distributions on the unit cube.
A rooted maximum counts edges in the Euclidean minimum spanning tree. The
infinite-volume formulation uses the Poisson empty-ball probability and
the marked Campbell identity, which define the Palm law needed in the bound.
-/

namespace EuclideanMST128602
open SimpleGraph MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X]

/-- An empty disk centered at z certifies nearest sites on its boundary. -/
def Nearest {V : Type*} (s : V → X) (z : X) (i : V) : Prop :=
  ∀ j, dist (s i) z ≤ dist (s j) z

def Delaunay {V : Type*} (s : V → X) (i j : V) : Prop :=
  i ≠ j ∧ ∃ z, Nearest s z i ∧ Nearest s z j

/-- On a Euclidean minimum spanning tree the unique path between any two sites
minimizes the length of its longest edge. This defines the tree independently
of an exhaustion of the plane. -/
def MinTree {V : Type*} (s : V → X) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ i j, ∃ p : T.Walk i j, p.IsPath ∧
    ∀ d ∈ p.darts, dist (s d.fst) (s d.snd) ≤ dist (s i) (s j)

/-- An enumeration of a locally finite set of sites. -/
def LocFinite {V : Type*} (s : V → X) : Prop :=
  ∀ z : X, ∀ r : ℝ, {i | dist (s i) z ≤ r}.Finite

end EuclideanMST128602

namespace EuclideanMST128602
open MeasureTheory
open scoped ENNReal
/-- Maximum number of MST edges from the site to any of its Delaunay neighbors. -/
noncomputable def maxHops {Pnt V : Type*} [PseudoMetricSpace Pnt] [Fintype V] (s : V → Pnt) (T : SimpleGraph V) (i : V) : ℕ := by
  classical
  exact Finset.univ.sup (fun j => if Delaunay s i j then T.dist i j else 0)

end EuclideanMST128602

namespace EuclideanMST128602
open MeasureTheory
open scoped ENNReal

/-- The unit-intensity Poisson void law and marked Campbell identity on metric balls
with growth function r ↦ vol*r^d. The mark law is the Palm law at a typical site. -/
structure BallPalmLaws {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω] (d : ℕ) (vol : ℝ) (μ : Measure Ω)
    (s : Ω → ℕ → X) (H : Ω → ℕ → ℕ) (ν : Measure ℕ) : Prop where
  void (z : X) (r : ℝ) (hr : 0<r) : μ {ω | ∀ i, r < dist (s ω i) z} =
    ENNReal.ofReal (Real.exp (-vol*r^d))
  measurable_hit (z : X) (r : ℝ) (L : ℕ) :
    MeasurableSet {ω | ∃ i, dist (s ω i) z ≤ r ∧ L < H ω i}
  campbell (z : X) (r : ℝ) (hr : 0<r) (L : ℕ) :
    (∫⁻ ω, ∑' i : ℕ, if dist (s ω i) z ≤ r ∧ L < H ω i then (1:ℝ≥0∞) else 0 ∂μ) =
      ENNReal.ofReal (vol*r^d) * ν {m | L < m}

end EuclideanMST128602

namespace EuclideanMST128602.Cube
open Set MeasureTheory ProbabilityTheory
noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def box (d : ℕ) (a b : ℝ) : Set (E d) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun _ => Icc a b)

def cubeLaw (d : ℕ) (a b : ℝ) : Measure (E d) := cond volume (box d a b)

def unitBallVol (d : ℕ) : ℝ := volume.real (Metric.ball (0 : E d) 1)

/-- Product law of N independent points uniformly distributed on the literal unit cube. -/
def sample (d N : ℕ) : Measure (Fin N → E d) := Measure.pi fun _ => cubeLaw d 0 1

def rootTailConstant (d : ℕ) : ℝ := 100000*(6:ℝ)^d/9

/-- Sample-size threshold for observing every dyadic scale through J. -/
def requiredSize (d J : ℕ) : ℝ :=
  (40 * (68:ℝ)^d / unitBallVol d) * (2:ℝ)^((d+1)*J)

end
end EuclideanMST128602.Cube

namespace OMA.S_mo_128602
open EuclideanMST128602 EuclideanMST128602.Cube MeasureTheory
open scoped ENNReal

/-- In one dimension Delaunay neighbors have tree distance one. In dimensions
at least two the expected maximum at a fixed labeled point diverges already
for independent points of the unit cube, with an explicit finite-sample
lower bound. In the stationary Poisson model any finite Palm mark dominating
those distances has infinite mean and the stated dyadic lower tail. -/
theorem main :
    (∀ {V : Type*} (s : V→ℝ) (T : SimpleGraph V), Function.Injective s → MinTree s T →
      ∀ a b, Delaunay s a b → T.dist a b = 1) ∧
    (∀ d N : ℕ, 0<N → ∃ T : (Fin N→E d) → SimpleGraph (Fin N),
      (∀ s, MinTree s (T s)) ∧ ∀ i j, Measurable (fun s => (T s).dist i j)) ∧
    (∀ d N : ℕ, 2≤d → 0<N → ∀ (T : (Fin N→E d) → SimpleGraph (Fin N)),
      (∀ i j, Measurable (fun s => (T s).dist i j)) →
      (∀ᵐ s ∂sample d N, MinTree s (T s)) → ∀ i : Fin N,
      (∀ᵐ s ∂sample d N, maxHops s (T s) i < N) ∧
      ∀ J : ℕ, requiredSize d J ≤ N →
        ENNReal.ofReal ((∑ j ∈ Finset.range J, 1/((j:ℝ)+1))/(2*rootTailConstant d)) ≤
          ∫⁻ s, (maxHops s (T s) i:ℝ≥0∞) ∂sample d N) ∧
    (∀ d : ℕ, 2≤d → ∀ B : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (T : (Fin N→E d) → SimpleGraph (Fin N)),
      (∀ i j, Measurable (fun s => (T s).dist i j)) →
      (∀ᵐ s ∂sample d N, MinTree s (T s)) → ∀ i : Fin N,
      ENNReal.ofReal B ≤ ∫⁻ s, (maxHops s (T s) i:ℝ≥0∞) ∂sample d N) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (d : ℕ), 2≤d → ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
      (s : Ω→ℕ→E d) (T : Ω→SimpleGraph ℕ) (H : Ω→ℕ→ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν],
      BallPalmLaws d (unitBallVol d) μ s H ν →
      (∀ᵐ ω ∂μ, LocFinite (s ω) ∧ MinTree (s ω) (T ω) ∧
        ∀ i j, Delaunay (s ω) i j → (T ω).dist i j ≤ H ω i) →
      (∀ n : ℕ, 1/((n:ℝ)+1) ≤ (100000*(3:ℝ)^d/9)*(2:ℝ)^n*(ν {m | (2:ℕ)^n < m}).toReal) ∧
      (∫⁻ m : ℕ, (m:ℝ≥0∞) ∂ν) = ⊤) := by
  sorry

end OMA.S_mo_128602
