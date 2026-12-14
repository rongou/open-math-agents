import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Eigenvalues of the Hodge-Laplace Operator on 2-Forms on S^3 (MO 452089)

On the round unit 3-sphere `S^3 = {x ∈ ℝ^4 | x₀² + x₁² + x₂² + x₃² = 1}`, right multiplication
by the unit imaginary quaternions `i, j, k` yields a global positively oriented orthonormal
frame `(E₁, E₂, E₃)` of left-invariant tangent vector fields satisfying `[E₁, E₂] = 2 E₃`
(cyclically), with dual orthonormal coframe `(θ¹, θ², θ³)` satisfying `dθ¹ = -2 θ² ∧ θ³`
(cyclically).

In this global orthonormal coframe:
- a smooth 1-form is `α = α₀ θ¹ + α₁ θ² + α₂ θ³`,
- a smooth 2-form is `ω = ω₀ (θ² ∧ θ³) + ω₁ (θ³ ∧ θ¹) + ω₂ (θ¹ ∧ θ²)`,
- a smooth 3-form is `h (θ¹ ∧ θ² ∧ θ³)`.

The exterior derivatives `d₀, d₁, d₂`, Hodge star `⋆`, codifferentials `d₂* = ⋆ d₁ ⋆` and
`d₃* = -⋆ d₀ ⋆`, and the Hodge-Laplace operator `Δ₂ = d₃* d₂ + d₁ d₂*` on `Ω²(S^3)` are
intrinsic operators on smooth forms on `S^3`.

The main theorem establishes that:
1. The minimal eigenvalue of `Δ₂` on `Ω²(S^3)` is `3` (realized by co-exact 2-forms such as
   `⋆ d(x₀|_{S^3})`).
2. The minimal eigenvalue of `Δ₂` restricted to closed 2-forms on `S^3` (such as restrictions
   of constant-coefficient 2-forms in `ℝ^4`) is `4`.
-/

namespace OMA.S_mo_452089

/-- Ambient Euclidean space `ℝ^4`. -/
abbrev R4 : Type := Fin 4 → ℝ

/-- The round unit 3-sphere `S^3 ⊂ ℝ^4`. -/
def unitSphere3 : Set R4 :=
  {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1}

/-- The global positively oriented orthonormal left-invariant frame `(E₁, E₂, E₃)` on `S^3`,
given at `x ∈ ℝ^4` by right multiplication by `i, j, k` in the quaternions. -/
def frameVec (a : Fin 3) (x : R4) : R4 :=
  match a with
  | 0 => fun j => match j with
    | 0 => -x 1
    | 1 => x 0
    | 2 => x 3
    | 3 => -x 2
  | 1 => fun j => match j with
    | 0 => -x 2
    | 1 => -x 3
    | 2 => x 0
    | 3 => x 1
  | 2 => fun j => match j with
    | 0 => -x 3
    | 1 => x 2
    | 2 => -x 1
    | 3 => x 0

/-- Directional derivative along the left-invariant frame vector field `E_a`. -/
noncomputable def frameDeriv (a : Fin 3) (f : R4 → ℝ) (x : R4) : ℝ :=
  fderiv ℝ f x (frameVec a x)

/-- Differential 1-forms on `S^3` expressed in the global orthonormal coframe `(θ¹, θ², θ³)`. -/
abbrev Form1 : Type := Fin 3 → R4 → ℝ

/-- Differential 2-forms on `S^3` expressed in the global orthonormal coframe
`(θ² ∧ θ³, θ³ ∧ θ¹, θ¹ ∧ θ²)`. -/
abbrev Form2 : Type := Fin 3 → R4 → ℝ

/-- Differential 3-forms on `S^3` expressed relative to the volume form `θ¹ ∧ θ² ∧ θ³`. -/
abbrev Form3 : Type := R4 → ℝ

/-- Smoothness of a 2-form on `S^3` (represented by smooth component functions on `ℝ^4`). -/
def IsSmoothForm2 (ω : Form2) : Prop :=
  ∀ i : Fin 3, ContDiff ℝ ⊤ (ω i)

/-- Exterior derivative `d₀ : Ω⁰(S^3) → Ω¹(S^3)`. -/
noncomputable def d0 (f : R4 → ℝ) : Form1 :=
  fun i x => frameDeriv i f x

/-- Exterior derivative `d₁ : Ω¹(S^3) → Ω²(S^3)` using `dθ¹ = -2 θ² ∧ θ³` (cyclically). -/
noncomputable def d1 (α : Form1) : Form2 :=
  fun i x => match i with
  | 0 => frameDeriv 1 (α 2) x - frameDeriv 2 (α 1) x - 2 * α 0 x
  | 1 => frameDeriv 2 (α 0) x - frameDeriv 0 (α 2) x - 2 * α 1 x
  | 2 => frameDeriv 0 (α 1) x - frameDeriv 1 (α 0) x - 2 * α 2 x

/-- Exterior derivative `d₂ : Ω²(S^3) → Ω³(S^3)`. -/
noncomputable def d2 (ω : Form2) : Form3 :=
  fun x => frameDeriv 0 (ω 0) x + frameDeriv 1 (ω 1) x + frameDeriv 2 (ω 2) x

/-- Codifferential `d₂* = ⋆ d₁ ⋆ : Ω²(S^3) → Ω¹(S^3)`. -/
noncomputable def codiff2 (ω : Form2) : Form1 :=
  d1 ω

/-- Codifferential `d₃* = -⋆ d₀ ⋆ : Ω³(S^3) → Ω²(S^3)`. -/
noncomputable def codiff3 (h : Form3) : Form2 :=
  fun i x => -(d0 h i x)

/-- The Hodge-Laplace operator `Δ₂ = d₃* d₂ + d₁ d₂*` on `Ω²(S^3)`. -/
noncomputable def hodgeLaplacian2 (ω : Form2) : Form2 :=
  fun i x => codiff3 (d2 ω) i x + d1 (codiff2 ω) i x

/-- Predicate asserting that a 2-form does not vanish identically on `S^3`. -/
def NonzeroOnS3 (ω : Form2) : Prop :=
  ∃ x ∈ unitSphere3, ∃ i : Fin 3, ω i x ≠ 0

/-- Predicate asserting that a 2-form is closed on `S^3`. -/
def IsClosed2 (ω : Form2) : Prop :=
  ∀ x ∈ unitSphere3, d2 ω x = 0

/-- `lam` is an eigenvalue of the Hodge-Laplace operator `Δ₂` on `Ω²(S^3)`. -/
def IsEigenvalue2 (lam : ℝ) : Prop :=
  ∃ ω : Form2, IsSmoothForm2 ω ∧ NonzeroOnS3 ω ∧
    ∀ x ∈ unitSphere3, ∀ i : Fin 3, hodgeLaplacian2 ω i x = lam * ω i x

/-- `lam` is an eigenvalue of `Δ₂` restricted to closed 2-forms on `S^3`. -/
def IsClosedEigenvalue2 (lam : ℝ) : Prop :=
  ∃ ω : Form2, IsSmoothForm2 ω ∧ NonzeroOnS3 ω ∧ IsClosed2 ω ∧
    ∀ x ∈ unitSphere3, ∀ i : Fin 3, hodgeLaplacian2 ω i x = lam * ω i x

/-- The minimal eigenvalue of the Hodge-Laplace operator `Δ = d* d + d d*` on `Ω²(S^3)` is `3`,
while its minimal eigenvalue on closed 2-forms on `S^3` is `4`. -/
theorem main :
    (IsEigenvalue2 3 ∧ ∀ lam : ℝ, IsEigenvalue2 lam → 3 ≤ lam) ∧
    (IsClosedEigenvalue2 4 ∧ ∀ lam : ℝ, IsClosedEigenvalue2 lam → 4 ≤ lam) := by
  sorry

end OMA.S_mo_452089
