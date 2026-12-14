import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_366707

/-- Membership in `SL(2, ℂ)`. -/
def IsSL2C (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  g.det = 1

/-- Membership in `SU(2)`. -/
def IsSU2 (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  g.conjTranspose * g = 1 ∧ g.det = 1

/-- Membership in the complex Lie algebra `sl(2, ℂ)`. -/
def IsSl2C (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X 0 0 + X 1 1 = 0

/-- Membership in the compact real Lie algebra `su(2)`. -/
def IsSu2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X.conjTranspose = -X ∧ X 0 0 + X 1 1 = 0

/-- Hermitian `2 × 2` matrix representing a Minkowski vector `(x₀, x₁, x₂, x₃) ∈ ℝ^{1,3}`. -/
def minkowskiMat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(x 0 : ℂ) + (x 3 : ℂ), (x 1 : ℂ) - Complex.I * (x 2 : ℂ)],
    ![(x 1 : ℂ) + Complex.I * (x 2 : ℂ), (x 0 : ℂ) - (x 3 : ℂ)]]

/-- Quaternionic `2 × 2` matrix representing a Euclidean vector `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def euclidMat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(x 0 : ℂ) + Complex.I * (x 3 : ℂ), (x 2 : ℂ) + Complex.I * (x 1 : ℂ)],
    ![-(x 2 : ℂ) + Complex.I * (x 1 : ℂ), (x 0 : ℂ) - Complex.I * (x 3 : ℂ)]]

/-- Explicit inverse conjugate-transpose `(g†)⁻¹` for `g ∈ SL(2, ℂ)`. -/
def invConjTranspose (g : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![star (g 1 1), -star (g 1 0)],
    ![-star (g 0 1), star (g 0 0)]]

/-- Left-handed Weyl spinor action of `SL(2, ℂ)` on `ℂ²`. -/
def spin13LeftAct (g : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  Matrix.mulVec g u

/-- Right-handed Weyl spinor action of `SL(2, ℂ)` on `ℂ²` via `(g†)⁻¹`. -/
def spin13RightAct (g : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  Matrix.mulVec (invConjTranspose g) v

/-- Four-dimensional complex Dirac spinor action of `Spin(1,3) ≃ SL(2, ℂ)` on `ℂ² × ℂ²`. -/
def spin13DiracAct (g : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (spin13LeftAct g ψ.1, spin13RightAct g ψ.2)

/-- Four-dimensional complex Dirac spinor action of `Spin(4) ≃ SU(2) × SU(2)` on `ℂ² × ℂ²`. -/
def spin4DiracAct (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  (Matrix.mulVec g₁ ψ.1, Matrix.mulVec g₂ ψ.2)

/-- Conjugate-linearity of a map on `ℂ²`. -/
def IsAntilinear2 (C : (Fin 2 → ℂ) → (Fin 2 → ℂ)) : Prop :=
  (∀ u v, C (u + v) = C u + C v) ∧ (∀ c : ℂ, ∀ u, C (c • u) = star c • C u)

/-- Conjugate-linearity of a map on the 4-dimensional Dirac spinor space `ℂ² × ℂ²`. -/
def IsAntilinearDirac (C : ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ((Fin 2 → ℂ) × (Fin 2 → ℂ))) : Prop :=
  (∀ x y, C (x + y) = C x + C y) ∧ (∀ c : ℂ, ∀ x, C (c • x) = star c • C x)

/-- Comparison of spinor representations of `Spin(1,3) ≃ SL(2, ℂ)` and
`Spin(4) ≃ SU(2) × SU(2)`: double covers of `SO⁺(1,3)` and `SO(4)`, complexification
`sl(2, ℂ) = su(2) ⊕ i·su(2)` and Weyl restriction to `SU(2)`, quaternionic structure and
non-existence of a 4D real Majorana spinor for `Spin(4)`, and non-real/non-quaternionic
2D Weyl spinors together with existence of a 4D real Majorana spinor for `Spin(1,3)`. -/
theorem main :
    -- (1a) Spin(1,3) ≃ SL(2, ℂ) double cover of SO⁺(1,3) on Hermitian matrices
    ((∀ g, IsSL2C g → ∀ x : Fin 4 → ℝ,
        (g * minkowskiMat x * g.conjTranspose).det =
          ((x 0 : ℂ) ^ 2 - (x 1 : ℂ) ^ 2 - (x 2 : ℂ) ^ 2 - (x 3 : ℂ) ^ 2) ∧
        (g * minkowskiMat x * g.conjTranspose).conjTranspose =
          g * minkowskiMat x * g.conjTranspose) ∧
      (∀ g, IsSL2C g →
        ((∀ x : Fin 4 → ℝ, g * minkowskiMat x * g.conjTranspose = minkowskiMat x) ↔
          g = 1 ∨ g = -1))) ∧
    -- (1b) Spin(4) ≃ SU(2) × SU(2) double cover of SO(4) on quaternionic matrices
    ((∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ → ∀ x : Fin 4 → ℝ,
        (g₁ * euclidMat x * g₂.conjTranspose).det =
          ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 + (x 2 : ℂ) ^ 2 + (x 3 : ℂ) ^ 2)) ∧
      (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
        ((∀ x : Fin 4 → ℝ, g₁ * euclidMat x * g₂.conjTranspose = euclidMat x) ↔
          (g₁ = 1 ∧ g₂ = 1) ∨ (g₁ = -1 ∧ g₂ = -1)))) ∧
    -- (2) Complexification sl(2, ℂ) = su(2) ⊕ i·su(2) and Weyl spinor restriction to SU(2)
    ((∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        IsSl2C A ↔ ∃! p : {X // IsSu2 X} × {Y // IsSu2 Y}, A = p.1.1 + Complex.I • p.2.1) ∧
      (∀ g, IsSL2C g →
        g.conjTranspose * invConjTranspose g = 1 ∧ invConjTranspose g * g.conjTranspose = 1) ∧
      (∀ g, IsSU2 g → invConjTranspose g = g) ∧
      (¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
        T.det ≠ 0 ∧ ∀ g, IsSL2C g → T * g = invConjTranspose g * T)) ∧
    -- (3) Spin(4): 2D Weyl spinors are quaternionic; 4D Dirac spinor has NO real Majorana structure
    ((∃ J, IsAntilinear2 J ∧
        (∀ g, IsSU2 g → ∀ u, J (Matrix.mulVec g u) = Matrix.mulVec g (J u)) ∧
        ∀ u, J (J u) = -u) ∧
      (¬ ∃ C, IsAntilinear2 C ∧
        (∀ g, IsSU2 g → ∀ u, C (Matrix.mulVec g u) = Matrix.mulVec g (C u)) ∧
        ∀ u, C (C u) = u) ∧
      (¬ ∃ C, IsAntilinearDirac C ∧
        (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
          ∀ ψ, C (spin4DiracAct g₁ g₂ ψ) = spin4DiracAct g₁ g₂ (C ψ)) ∧
        ∀ ψ, C (C ψ) = ψ) ∧
      (∃ J, IsAntilinearDirac J ∧
        (∀ g₁ g₂, IsSU2 g₁ → IsSU2 g₂ →
          ∀ ψ, J (spin4DiracAct g₁ g₂ ψ) = spin4DiracAct g₁ g₂ (J ψ)) ∧
        ∀ ψ, J (J ψ) = -ψ)) ∧
    -- (4) Spin(1,3): 2D Weyl spinors have no nonzero antilinear endomorphism, while 4D Dirac has a 4D real Majorana subspace
    ((∀ C, IsAntilinear2 C →
        (∀ g, IsSL2C g → ∀ u, C (spin13LeftAct g u) = spin13LeftAct g (C u)) →
        ∀ u, C u = 0) ∧
      (∀ C, IsAntilinear2 C →
        (∀ g, IsSL2C g → ∀ v, C (spin13RightAct g v) = spin13RightAct g (C v)) →
        ∀ v, C v = 0) ∧
      (∃ C, IsAntilinearDirac C ∧
        (∀ g, IsSL2C g → ∀ ψ, C (spin13DiracAct g ψ) = spin13DiracAct g (C ψ)) ∧
        (∀ ψ, C (C ψ) = ψ) ∧
        ∃ Φ : (Fin 4 → ℝ) → {ψ : (Fin 2 → ℂ) × (Fin 2 → ℂ) // C ψ = ψ},
          Function.Bijective Φ ∧
          (∀ x y, (Φ (x + y)).1 = (Φ x).1 + (Φ y).1) ∧
          (∀ r : ℝ, ∀ x, (Φ (r • x)).1 = (r : ℂ) • (Φ x).1))) := by
  sorry

end OMA.S_mo_366707
