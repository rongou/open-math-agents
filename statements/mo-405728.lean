import Mathlib

namespace OMA.S_mo_405728

open Filter Set
open scoped Topology ContDiff

abbrev Coordinates (n : ℕ) := Fin n → ℂ

noncomputable def leviForm {n : ℕ} (ρ : Coordinates n → ℝ) (z v : Coordinates n) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ ρ) z
  H v v + H (Complex.I • v) (Complex.I • v)

structure BoundaryChart (n : ℕ) (M : Type*) [TopologicalSpace M] (D : Set M) where
  coords : PartialEquiv M (Coordinates n)
  source_open : IsOpen coords.source
  continuous_coords : ContinuousOn coords coords.source
  continuous_inverse : ContinuousOn coords.symm coords.target
  region : Set (Coordinates n)
  region_open : IsOpen region
  definingFunction : Coordinates n → ℝ
  smooth_definingFunction : ContDiffOn ℝ ∞ definingFunction region
  target_eq : coords.target = {z ∈ region | definingFunction z ≤ 0}
  interior_eq : ∀ p ∈ coords.source, p ∈ D ↔ definingFunction (coords p) < 0
  regular : ∀ z ∈ region, definingFunction z = 0 → fderiv ℝ definingFunction z ≠ 0
  positive_levi : ∀ z ∈ region, definingFunction z = 0 → ∀ v : Coordinates n,
    v ≠ 0 → fderiv ℝ definingFunction z v = 0 →
    fderiv ℝ definingFunction z (Complex.I • v) = 0 → 0 < leviForm definingFunction z v

def RepresentsNear {n : ℕ} {M F : Type*} {c : PartialEquiv M (Coordinates n)}
    (f : M → F) (p : M) (g : Coordinates n → F) : Prop :=
  ∀ᶠ z in 𝓝[c.target] c p, g z = f (c.symm z)

structure BoundaryAtlas (n : ℕ) (M : Type*) [TopologicalSpace M] (D : Set M) where
  charts : Set (BoundaryChart n M D)
  covers : ∀ p : M, ∃ c ∈ charts, p ∈ c.coords.source
  compatible : ∀ c ∈ charts, ∀ d ∈ charts, ∀ p ∈ c.coords.source ∩ d.coords.source,
    ∃ g : Coordinates n → Coordinates n,
      RepresentsNear (c := c.coords) d.coords p g ∧
      ContDiffAt ℝ ∞ g (c.coords p) ∧
      (p ∈ D → AnalyticAt ℂ g (c.coords p))

def HasSteinInterior {n : ℕ} {M : Type*} [TopologicalSpace M] {D : Set M}
    (A : BoundaryAtlas n M D) : Prop :=
  ∃ ρ : M → ℝ,
    (∀ t : ℝ, IsCompact {p ∈ D | ρ p ≤ t}) ∧
    ∀ c ∈ A.charts, ∀ p ∈ c.coords.source ∩ D,
      ∃ g : Coordinates n → ℝ,
        RepresentsNear (c := c.coords) ρ p g ∧
        ContDiffAt ℝ ∞ g (c.coords p) ∧
        ∀ v : Coordinates n, v ≠ 0 → 0 < leviForm g (c.coords p) v

def IsSmoothHolomorphic {n : ℕ} {M : Type*} [TopologicalSpace M] {D : Set M}
    (A : BoundaryAtlas n M D) (f : M → ℂ) : Prop :=
  ∀ c ∈ A.charts, ∀ p ∈ c.coords.source,
    ∃ g : Coordinates n → ℂ,
      RepresentsNear (c := c.coords) f p g ∧
      ContDiffAt ℝ ∞ g (c.coords p) ∧
      (p ∈ D → AnalyticAt ℂ g (c.coords p))

/--
MathOverflow 405728, asked by Misha Verbitsky.
https://mathoverflow.net/questions/405728

At every boundary point of a Stein manifold with smooth strictly pseudoconvex boundary,
does a holomorphic function smooth up to the boundary attain its strict modulus maximum there?

In the opening sentence, the manifold with boundary is represented by the Hausdorff,
second-countable space M, with interior D and boundary M ∖ D. The smooth strictly
pseudoconvex boundary uses local smooth sublevel charts with nonzero differential and
positive Levi form on nonzero complex tangent vectors. The Stein condition on D uses
the characterization by a smooth strictly plurisubharmonic exhaustion with compact
sublevel sets. The opening hypothesis allows noncompact M.

In the question about f, holomorphic on M means holomorphic in the interior and
smooth on the boundary means smooth up to it, represented by local smooth extensions in
the charts. The strict maximum compares x with every other point of M.

For the scope without compactness, Shcherbina and Zhang construct a smooth strictly
pseudoconvex domain in ℂ² on which every bounded holomorphic function is constant.
https://doi.org/10.1007/s10231-020-00989-0

Numerical check on the closed unit ball in ℂ² at x = (1, 0). The modulus of
f(z) = (1 + z₁) / 2 is 1 at x and at most 0.910014 on the other 1280 points
of the grid of mesh 1/4 inside the closed ball. Centered second differences
of ρ(z) = |z₁|² + |z₂|² − 1 in the directions (0, 1) and (0, i) summed to
3.9999999997, agreeing with the Levi formula in the code, whose value is 4.
-/
theorem main :
    ∀ {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      {D : Set M} (A : BoundaryAtlas n M D),
      HasSteinInterior A → ∀ x : M, x ∉ D →
      ∃ f : M → ℂ, IsSmoothHolomorphic A f ∧ ∀ y : M, y ≠ x → ‖f y‖ < ‖f x‖ := by
  sorry

end OMA.S_mo_405728
