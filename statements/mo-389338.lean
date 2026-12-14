import Mathlib

/-!
# Holomorphic sectional curvature and Kobayashi hyperbolicity

Source: https://mathoverflow.net/questions/389338
Asker: GradStudent

If the holomorphic sectional curvature of a compact Hermitian manifold is strictly
negative in every nonzero direction outside a finite set of points, then the
manifold is Kobayashi hyperbolic.

The opening sentence supplies a compact finite-dimensional complex manifold and
a smooth positive definite Hermitian metric on its complex tangent spaces.
The finite-exception question quantifies over all nonzero directions at each
point outside the exceptional set and imposes no separate sign condition there.
A finite set can be empty or a singleton. The Chern convention follows the
Hermitian setting and the reference in YangMills's comment,
https://arxiv.org/abs/2011.11379.
Kobayashi hyperbolicity means separation of distinct points by the disk-chain
pseudodistance. Between different components the chain lower bound is vacuous,
corresponding to infinite extended pseudodistance. The disk distance is normalized
to give arctanh of the radius along a segment from the origin.

Numerical controls for the coordinate curvature formula in complex dimension
one used centered differences at 0 and 0.2 + 0.3i. The flat coefficient 1,
the disk coefficient (1 − |z|²)⁻², the spherical coefficient (1 + |z|²)⁻²,
and the flat coefficient exp(2 Re z) gave the predicted Chern curvatures
0, −2, 2, and 0, respectively, within 10⁻⁵. The disk distance formula gave
0 for coincident origins and log(3)/2 between 0 and 1/2.

Not stated here: The post already gives a negative answer for nonpositive curvature
alone. Scalar curvature and general curvature constraints are a separate follow-up.
-/

namespace OMA.S_mo_389338

open scoped Manifold ContDiff

universe u

abbrev Coordinates (n : ℕ) := Fin n → ℂ

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

abbrev ComplexTangent (x : M) :=
  TangentSpace (𝓘(ℂ, Coordinates n)) x

abbrev TangentForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] :=
  (x : M) → ComplexTangent (n := n) x →ₗ⋆[ℂ] ComplexTangent (n := n) x →ₗ[ℂ] ℂ

/-- Pull the tangent form back through the inverse chart at x. -/
noncomputable def coordinateForm (g : TangentForm n M)
    (x : M) (z u v : Coordinates n) : ℂ :=
  let invChart := (chartAt (Coordinates n) x).symm
  let d := mfderiv (𝓘(ℂ, Coordinates n)) (𝓘(ℂ, Coordinates n)) invChart z
  g (invChart z) (d u) (d v)

structure HermitianMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] where
  form : TangentForm n M
  hermitian : ∀ (x : M) (u v : ComplexTangent (n := n) x),
    star (form x u v) = form x v u
  positive : ∀ (x : M) (v : ComplexTangent (n := n) x), v ≠ 0 → 0 < (form x v v).re
  smooth : ∀ (x : M) (u v : Coordinates n),
    ContDiffOn ℝ ∞ (fun z => coordinateForm form x z u v)
      (chartAt (Coordinates n) x).target

noncomputable def del (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  (fderiv ℝ f t 1 - Complex.I * fderiv ℝ f t Complex.I) / 2

noncomputable def delBar (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  (fderiv ℝ f t 1 + Complex.I * fderiv ℝ f t Complex.I) / 2

def basisVector (i : Fin n) : Coordinates n :=
  Pi.single i 1

/-- Chern holomorphic sectional curvature in a holomorphic coordinate frame.
The coordinate direction v represents a tangent vector at x. -/
noncomputable def holomorphicSectionalCurvature (g : HermitianMetric n M)
    (x : M) (v : Coordinates n) : ℝ :=
  let z := chartAt (Coordinates n) x x
  let h := coordinateForm g.form x
  let H : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => h z (basisVector i) (basisVector j)
  let b : Coordinates n := fun i => del (fun t => h (z + t • v) (basisVector i) v) 0
  let w := (H⁻¹).mulVec b
  let mixed := delBar (del (fun t => h (z + t • v) v v)) 0
  ((h z w w).re - mixed.re) / (h z v v).re ^ 2

def unitDisk : Set ℂ := Metric.ball 0 1

noncomputable def poincareDistance (a b : ℂ) : ℝ :=
  let r := ‖(a - b) / (1 - star a * b)‖
  Real.log ((1 + r) / (1 - r)) / 2

/-- Finite chains of holomorphic disks with matching endpoints and their total length. -/
inductive DiskChain (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] : M → M → ℝ → Prop where
  | nil (x : M) : DiskChain n M x x 0
  | cons (f : ℂ → M) (a b : ℂ) (ha : a ∈ unitDisk) (hb : b ∈ unitDisk)
      (hf : ContMDiffOn (𝓘(ℂ, ℂ)) (𝓘(ℂ, Coordinates n)) ∞ f unitDisk)
      {y : M} {length : ℝ} (tail : DiskChain n M (f b) y length) :
      DiskChain n M (f a) y (poincareDistance a b + length)

def KobayashiHyperbolic (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] : Prop :=
  ∀ ⦃x y : M⦄, x ≠ y →
    ∃ ε : ℝ, 0 < ε ∧ ∀ length : ℝ, DiskChain n M x y length → ε ≤ length

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] (g : HermitianMetric n M)
      (S : Set M), S.Finite →
      (∀ (x : M), x ∉ S → ∀ (v : Coordinates n), v ≠ 0 →
        holomorphicSectionalCurvature g x v < 0) →
      KobayashiHyperbolic n M := by
  sorry

end OMA.S_mo_389338
