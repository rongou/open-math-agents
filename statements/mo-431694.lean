import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

/-! # Derivative of anti-self-dual forms on Kähler space
Source: https://mathoverflow.net/questions/431694
Credit: @yhay81

On a 4-dimensional Kähler manifold, the space of 2-forms splits at each point
into self-dual and anti-self-dual 2-forms, corresponding to the Lie algebra
decomposition `so(4) = su(2)_+ ⊕ su(2)_-`. In an orthonormal frame, a
metric-compatible connection `∇_X` acts on 2-forms by the matrix commutator
`ad(ω)` for a skew-symmetric matrix `ω ∈ so(4)`.

We formalize explicit self-dual and anti-self-dual quaternionic bases
`(J₁, J₂, J₃)` and `(Jbar₁, Jbar₂, Jbar₃)` in `so(4)` and prove that:
1. Both triples are skew-symmetric, satisfy the quaternionic algebra relations,
   and commute with each other (`[Jₐ, Jbar_b] = 0`).
2. A skew-symmetric connection matrix `ω ∈ so(4)` satisfies the Kähler
   condition `[ω, J₁] = 0` if and only if `ω` lies in the 4-dimensional
   centralizer `u(2) = span {J₁, Jbar₁, Jbar₂, Jbar₃}`.
3. For every such `ω`, the self-dual basis satisfies the single-parameter
   differential relations `[ω, J₁] = 0`, `[ω, J₂] = p • J₃`,
   `[ω, J₃] = -p • J₂`, whereas the anti-self-dual basis satisfies the general
   `so(3)` cross-product relations with three completely unconstrained real
   parameters `(a₁, a₂, a₃)`.
-/

namespace OMA.S_mo_431694

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def comm (A B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A * B - B * A

/-- First self-dual quaternionic basis element `J^(1)` (left multiplication by `i`). -/
def J₁ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]

/-- Second self-dual quaternionic basis element `J^(2)` (left multiplication by `j`). -/
def J₂ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Third self-dual quaternionic basis element `J^(3)` (left multiplication by `k`). -/
def J₃ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, -1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]

/-- First anti-self-dual quaternionic basis element `Jbar^(1)` (right multiplication by `-i`). -/
def Jbar₁ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]

/-- Second anti-self-dual quaternionic basis element `Jbar^(2)` (right multiplication by `-j`). -/
def Jbar₂ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Third anti-self-dual quaternionic basis element `Jbar^(3)` (right multiplication by `-k`). -/
def Jbar₃ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]]

theorem main :
    (J₁.transpose = -J₁ ∧ J₂.transpose = -J₂ ∧ J₃.transpose = -J₃ ∧
     Jbar₁.transpose = -Jbar₁ ∧ Jbar₂.transpose = -Jbar₂ ∧ Jbar₃.transpose = -Jbar₃) ∧
    (J₁ * J₁ = -1 ∧ J₂ * J₂ = -1 ∧ J₃ * J₃ = -1 ∧
     J₁ * J₂ = J₃ ∧ J₂ * J₃ = J₁ ∧ J₃ * J₁ = J₂) ∧
    (Jbar₁ * Jbar₁ = -1 ∧ Jbar₂ * Jbar₂ = -1 ∧ Jbar₃ * Jbar₃ = -1 ∧
     Jbar₁ * Jbar₂ = Jbar₃ ∧ Jbar₂ * Jbar₃ = Jbar₁ ∧ Jbar₃ * Jbar₁ = Jbar₂) ∧
    (comm J₁ Jbar₁ = 0 ∧ comm J₁ Jbar₂ = 0 ∧ comm J₁ Jbar₃ = 0 ∧
     comm J₂ Jbar₁ = 0 ∧ comm J₂ Jbar₂ = 0 ∧ comm J₂ Jbar₃ = 0 ∧
     comm J₃ Jbar₁ = 0 ∧ comm J₃ Jbar₂ = 0 ∧ comm J₃ Jbar₃ = 0) ∧
    (∀ ω : Matrix (Fin 4) (Fin 4) ℝ, ω.transpose = -ω →
      (comm ω J₁ = 0 ↔
        ∃ p a₁ a₂ a₃ : ℝ,
          ω = (p / 2) • J₁ - (a₁ / 2) • Jbar₁ - (a₂ / 2) • Jbar₂ - (a₃ / 2) • Jbar₃)) ∧
    (∀ p a₁ a₂ a₃ : ℝ,
      let ω := (p / 2) • J₁ - (a₁ / 2) • Jbar₁ - (a₂ / 2) • Jbar₂ - (a₃ / 2) • Jbar₃
      ω.transpose = -ω ∧
      comm ω J₁ = 0 ∧
      comm ω J₂ = p • J₃ ∧
      comm ω J₃ = (-p) • J₂ ∧
      comm ω Jbar₁ = a₂ • Jbar₃ - a₃ • Jbar₂ ∧
      comm ω Jbar₂ = a₃ • Jbar₁ - a₁ • Jbar₃ ∧
      comm ω Jbar₃ = a₁ • Jbar₂ - a₂ • Jbar₁ ∧
      ∀ p' a₁' a₂' a₃' : ℝ,
        (p' / 2) • J₁ - (a₁' / 2) • Jbar₁ - (a₂' / 2) • Jbar₂ - (a₃' / 2) • Jbar₃ = ω →
        p' = p ∧ a₁' = a₁ ∧ a₂' = a₂ ∧ a₃' = a₃) := by
  sorry

end OMA.S_mo_431694
