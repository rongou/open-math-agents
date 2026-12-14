import Mathlib

namespace OMA.S_mo_439769

open Set Manifold
open scoped ContDiff

abbrev Coordinates (d : ℕ) := Fin d → ℝ

abbrev AmbientCoordinates (d : ℕ) := Coordinates d × ℝ

abbrev Time := Set.Icc (0 : ℝ) 1

def clampTime (t : ℝ) : Time :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

section Charts

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

structure SmoothChart where
  chart : OpenPartialHomeomorph X E
  smoothToFun : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ chart chart.source
  smoothInvFun : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ chart.symm chart.target

end Charts

section Isotopies

variable {d : ℕ} {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]

def SmoothIsotopy (H : N × Time → M) : Prop :=
  ContMDiffOn ((𝓘(ℝ, Coordinates d)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, AmbientCoordinates d)) ∞
    (fun z : N × ℝ => H (z.1, clampTime z.2)) {z | z.2 ∈ Icc (0 : ℝ) 1} ∧
  ∀ t : Time, IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, AmbientCoordinates d)) ∞
    (fun p : N => H (p, t))

def Flattens (K : Set M) (c : SmoothChart (X := M) (E := AmbientCoordinates d)) :
    Prop :=
  ∀ q ∈ c.chart.source, q ∈ K ↔ (c.chart q).2 = 0

def ClosedHypersurface (K : Set M) : Prop :=
  IsClosed K ∧ ∀ q ∈ K, ∃ c : SmoothChart (X := M) (E := AmbientCoordinates d),
    q ∈ c.chart.source ∧ Flattens K c

def Tangency (K : Set M) (H : N × Time → M) (z : N × Time) : Prop :=
  H z ∈ K ∧ ∃ c : SmoothChart (X := M) (E := AmbientCoordinates d),
    H z ∈ c.chart.source ∧ Flattens K c ∧
    mfderiv (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ))
      (fun p : N => (c.chart (H (p, z.2))).2) z.1 = 0

def MorseNormalForm (K : Set M) (H : N × Time → M) (z : N × Time) : Prop :=
  ∃ (a : SmoothChart (X := N) (E := Coordinates d))
    (b : SmoothChart (X := M) (E := AmbientCoordinates d))
    (ε : Fin d → ℝ) (δ : ℝ),
    z.1 ∈ a.chart.source ∧ a.chart z.1 = 0 ∧
    H z ∈ b.chart.source ∧ b.chart (H z) = 0 ∧ Flattens K b ∧
    (∀ i, ε i = -1 ∨ ε i = 1) ∧ 0 < δ ∧
    ∀ p ∈ a.chart.source, ∀ t : Time, |(t : ℝ) - (z.2 : ℝ)| < δ →
      H (p, t) ∈ b.chart.source ∧
      b.chart (H (p, t)) =
        (a.chart p, (t : ℝ) - (z.2 : ℝ) + ∑ i, ε i * (a.chart p i) ^ 2)

structure WhitneyTest (H : N × Time → M) where
  sourceChart : SmoothChart (X := N) (E := Coordinates d)
  targetChart : SmoothChart (X := M) (E := AmbientCoordinates d)
  points : Set (Coordinates d × ℝ)
  compact : IsCompact points
  within_source : points ⊆ sourceChart.chart.target ×ˢ Icc (0 : ℝ) 1
  within_target : ∀ z ∈ points,
    H (sourceChart.chart.symm z.1, clampTime z.2) ∈ targetChart.chart.source

def WhitneyTest.inCoordinates {H : N × Time → M} (test : WhitneyTest (d := d) H)
    (G : N × Time → M) (z : Coordinates d × ℝ) : AmbientCoordinates d :=
  test.targetChart.chart (G (test.sourceChart.chart.symm z.1, clampTime z.2))

def WhitneyTest.close {H : N × Time → M} (test : WhitneyTest (d := d) H)
    (G : N × Time → M) (r : ℕ) (ε : ℝ) : Prop :=
  let slab : Set (Coordinates d × ℝ) := Set.univ ×ˢ Icc (0 : ℝ) 1
  ∀ z ∈ test.points,
    G (test.sourceChart.chart.symm z.1, clampTime z.2) ∈ test.targetChart.chart.source ∧
    ∀ j ≤ r,
      ‖iteratedFDerivWithin ℝ j (test.inCoordinates G) slab z -
        iteratedFDerivWithin ℝ j (test.inCoordinates H) slab z‖ < ε

end Isotopies

/--
The finite Morse tangency part of https://mathoverflow.net/questions/439769,
asked by asymmetriad. Every smooth isotopy of a compact manifold of dimension
n minus one into an n-manifold admits arbitrarily close smooth isotopies
whose tangencies to the fixed closed hypersurface are finite, occur at
distinct interior times and have the stated quadratic coordinate expression.

The opening sentences specify smooth manifolds of dimensions n minus one and n.
Manifold means Hausdorff, second countable and without boundary, with boundary
allowed in the specified time factor. We use d plus one for n, and a closed
subset locally given by a coordinate hyperplane for the closed submanifold K.
The phrase about distinct times is represented by injectivity of the time
projection on the finite set of all tangencies. The coordinates around p
depend on p alone, as in the displayed local formula. Time uses the original
real parameter. The reference to arbitrary Whitney closeness is expressed by
finite families of compact coordinate tests and uniform bounds on derivatives
through any finite order. On the compact source this gives the smooth Whitney
topology. Time derivatives at the ends of the interval are taken within the
slab. Clamping extends the functions used in the derivative tests to the
ambient real time line and agrees with the time parameter on the slab.
The perturbation has no prescribed endpoint values.

Not stated here: the regular-interval pair homeomorphisms and the informal
compression move describe the subsequent global decomposition. The final edit
suggests a broader codimension range beyond the displayed local claim.

For both signs in dimension two, numerical substitution at time offsets
minus one sixteenth, zero and one sixteenth and spatial coordinates minus one
quarter, zero and one quarter matched the counts from solving the quadratic
equation. Evaluating the spatial derivative at those intersections detected
only the point at zero spatial coordinate and zero time offset as a tangency.

Lemma 2.7 of https://arxiv.org/html/2303.11227v3#S2.Thmtheorem7 proves
approximation by compatible isotopies, which gives this case by compactness
of the source.
-/
theorem main :
    ∀ {d : ℕ}, 0 < d → ∀ {N M : Type*}
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Coordinates d) N] [ChartedSpace (AmbientCoordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ N] [IsManifold (𝓘(ℝ, AmbientCoordinates d)) ∞ M],
    ∀ (K : Set M), ClosedHypersurface (d := d) K →
    ∀ (H : N × Time → M), SmoothIsotopy (d := d) H →
    ∀ (tests : List (WhitneyTest (d := d) H)) (r : ℕ) (ε : ℝ), 0 < ε →
      ∃ G : N × Time → M, SmoothIsotopy (d := d) G ∧
        (∀ test ∈ tests, test.close G r ε) ∧
        let T : Set (N × Time) := {z | Tangency (d := d) K G z}
        T.Finite ∧ Set.InjOn Prod.snd T ∧
          ∀ z ∈ T, 0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 ∧ MorseNormalForm (d := d) K G z := by
  sorry

end OMA.S_mo_439769
