import Mathlib

/-!
# Holonomy of a foliation with trivial normal bundle

MathOverflow question by Ben C, https://mathoverflow.net/questions/440761.
Credit: @evnsnclr

On a compact Kähler manifold, a compact leaf of a regular holomorphic foliation
with holomorphically trivial normal bundle has trivial holonomy.

The opening paragraph specifies a holomorphic foliation inside the tangent
bundle and takes its quotient as the normal bundle. We use the regular convention, with complex leaf
dimension `p` and codimension `k`. Both range over all natural numbers. The
foliation charts have product images and convex horizontal slices, which can
always be obtained by shrinking regular foliation charts.
The ambient complex manifold is Hausdorff and second countable, with no boundary.
The Kähler hypothesis is expressed in complex charts by a smooth Hermitian
Riemannian metric with closed fundamental two-form.

The asker clarifies in comment 1137368 that triviality is as a holomorphic
vector bundle. In foliation charts the normal quotient is the transverse
coordinate space, so its trivialization is a family of invertible holomorphic
linear maps that glue by the transverse derivative of chart changes.

The opening paragraph asks about a compact leaf and its holonomy. A leaf is
the plaque-chain class of a base point, with the intrinsic topology from the
plaques. Its holonomy is the group of transverse germs obtained from loops of
plaques and chart changes. The conclusion requires every such return germ to be
the identity, at every base point of a compact leaf.

Not stated here: the tubular neighborhood formulation and the question about
trivializing the Reeb-stability model, which motivate the central holonomy
question, and the suggestion about dropping the Kähler and holomorphic hypotheses.

Nicolast's answer uses local primitives of the closed holomorphic
conormal forms. See https://mathoverflow.net/a/444672.

Controls used exact rational arithmetic. For the flat metric in one complex
dimension, all 625 ordered pairs of vectors in the grid `[-2,2]²` satisfied
symmetry and invariance under multiplication by `i`. Two inverse affine
transverse chart changes composed to the identity at five samples near zero,
with their conormal coefficients satisfying the derivative gluing rule. A
contraction fixed the base point and differed from the identity at the four
nonzero samples. In Lean, the plaque inclusions were checked to be continuous
for the chosen leaf topology, and the codimension-zero return germs were
checked to be identities.
-/

namespace OMA.S_mo_440761

open Filter Set
open scoped ContDiff Manifold Topology

abbrev Coordinates (n : ℕ) := Fin n → ℂ

abbrev Model (p k : ℕ) := Coordinates p × Coordinates k

/-- Coordinate coefficients of a Kähler metric and their transformation rule. -/
def HasKahlerMetric (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace X] [ChartedSpace E X] :
    Prop :=
  ∃ g : X → E → (E →L[ℝ] E →L[ℝ] ℝ),
    (∀ a, ContDiffOn ℝ ∞ (g a) (chartAt E a).target) ∧
    (∀ a z, z ∈ (chartAt E a).target →
      (∀ u, u ≠ 0 → 0 < g a z u u) ∧
      (∀ u v, g a z u v = g a z v u ∧
        g a z (Complex.I • u) (Complex.I • v) = g a z u v)) ∧
    (∀ a b z, z ∈ (chartAt E a).target →
      (chartAt E a).symm z ∈ (chartAt E b).source →
      let change : E → E := chartAt E b ∘ (chartAt E a).symm
      let D := fderiv ℂ change z
      ∀ u v, g a z u v = g b (change z) (D u) (D v)) ∧
    (∀ a z, z ∈ (chartAt E a).target →
      let form : E → E → E → ℝ := fun t u v => g a t (Complex.I • u) v
      ∀ u v w,
        fderiv ℝ (fun t => form t v w) z u +
        fderiv ℝ (fun t => form t w u) z v +
        fderiv ℝ (fun t => form t u v) z w = 0)

section Foliations

variable {p k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model p k) X]

/-- A holomorphic foliation chart with connected horizontal slices. -/
structure FoliationChart (p k : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model p k) X] where
  chart : OpenPartialHomeomorph X (Model p k)
  holomorphic : ContMDiffOn 𝓘(ℂ, Model p k) 𝓘(ℂ, Model p k) ω chart chart.source
  holomorphic_inv :
    ContMDiffOn 𝓘(ℂ, Model p k) 𝓘(ℂ, Model p k) ω chart.symm chart.target
  horizontal : Set (Coordinates p)
  transverse : Set (Coordinates k)
  target_eq : chart.target = horizontal ×ˢ transverse
  horizontal_convex : Convex ℝ horizontal

def FoliationChart.plaque (c : FoliationChart p k X) (t : Coordinates k) : Set X :=
  {x ∈ c.chart.source | (c.chart x).2 = t}

/-- On the overlap, the germ of the new transverse coordinate depends only on
the old transverse coordinate. -/
def FoliationChart.IsTransverseChange (c d : FoliationChart p k X) (x : X)
    (h : Coordinates k → Coordinates k) : Prop :=
  x ∈ c.chart.source ∧ x ∈ d.chart.source ∧
    AnalyticAt ℂ h (c.chart x).2 ∧
    (fun y => (d.chart y).2) =ᶠ[𝓝 x] fun y => h (c.chart y).2

structure HolomorphicFoliation (p k : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Model p k) X] where
  charts : Set (FoliationChart p k X)
  covers : ∀ x : X, ∃ c : charts, x ∈ c.val.chart.source
  compatible : ∀ (c d : charts) (x : X), x ∈ c.val.chart.source →
    x ∈ d.val.chart.source → ∃ h, c.val.IsTransverseChange d.val x h

/-- A holomorphic isomorphism from the normal quotient bundle to the trivial
bundle, written in the trivializations induced by foliation charts. -/
def HolomorphicFoliation.HasTrivialNormalBundle (F : HolomorphicFoliation p k X) : Prop :=
  ∃ A : F.charts → Model p k → (Coordinates k →L[ℂ] Coordinates k),
    (∀ c, AnalyticOnNhd ℂ (A c) c.val.chart.target) ∧
    (∀ c z, z ∈ c.val.chart.target → Function.Bijective (A c z)) ∧
    (∀ (c d : F.charts) (x : X), x ∈ c.val.chart.source → x ∈ d.val.chart.source →
      let change : Model p k → Model p k := d.val.chart ∘ c.val.chart.symm
      let z := c.val.chart x
      ∀ v : Coordinates k,
        A c z v = A d (d.val.chart x) ((fderiv ℂ change z (0, v)).2))

def HolomorphicFoliation.leaf (F : HolomorphicFoliation p k X) (x : X) : Set X :=
  {y | Relation.EqvGen (fun a b =>
    ∃ (c : F.charts) (t : Coordinates k), a ∈ c.val.plaque t ∧ b ∈ c.val.plaque t) x y}

/-- The final topology for all plaque inclusions, with the intrinsic plaque
topology on each leaf. Lean orders topologies by reverse inclusion of open sets. -/
abbrev HolomorphicFoliation.leafTopology (F : HolomorphicFoliation p k X) : TopologicalSpace X :=
  ⨆ (c : F.charts) (t : Coordinates k),
    TopologicalSpace.coinduced (Subtype.val : c.val.plaque t → X) inferInstance

/-- A finite chain of plaque moves and chart changes, represented by a function
defined near the initial transverse coordinate. Chart changes are used as germs. -/
inductive HolonomyTransport (F : HolomorphicFoliation p k X) :
    F.charts → X → F.charts → X → (Coordinates k → Coordinates k) → Prop
  | alongPlaque (c : F.charts) (t : Coordinates k) (x y : X)
      (hx : x ∈ c.val.plaque t) (hy : y ∈ c.val.plaque t) :
      HolonomyTransport F c x c y id
  | changeChart (c d : F.charts) (x : X) (h : Coordinates k → Coordinates k)
      (hh : c.val.IsTransverseChange d.val x h) :
      HolonomyTransport F c x d x h
  | comp {c d e : F.charts} {x y z : X} {h₁ h₂ : Coordinates k → Coordinates k}
      (first : HolonomyTransport F c x d y h₁)
      (second : HolonomyTransport F d y e z h₂) :
      HolonomyTransport F c x e z (h₂ ∘ h₁)

def HolomorphicFoliation.HasTrivialHolonomyAt (F : HolomorphicFoliation p k X)
    (x : X) : Prop :=
  ∀ (c : F.charts) (h : Coordinates k → Coordinates k),
    HolonomyTransport F c x c x h → h =ᶠ[𝓝 (c.val.chart x).2] id

end Foliations

theorem main :
    ∀ {p k : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [CompactSpace X] [ChartedSpace (Model p k) X]
      [IsManifold 𝓘(ℂ, Model p k) ω X],
      HasKahlerMetric (Model p k) X →
      ∀ (F : HolomorphicFoliation p k X), F.HasTrivialNormalBundle →
        ∀ x : X, @IsCompact X F.leafTopology (F.leaf x) → F.HasTrivialHolonomyAt x := by
  sorry

end OMA.S_mo_440761
