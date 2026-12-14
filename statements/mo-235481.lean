import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# False optima for bilinear control on compact Lie groups (mo-235481)

Consider the bilinear control system `dY_t/dt = (A + w(t) B) Y_t` on the compact semisimple
Lie group `SO(3)` (with Lie algebra `so(3)`), where `A, B ∈ so(3)` generate `so(3)` under
the Lie bracket, and `J : SO(3) → [0, 1]` is a smooth Morse objective with a unique global
maximum, a unique global minimum, and saddle points.

The answer to whether `F[w] = J(V_T[w])` has no false local optima is **no** in general due to
singular controls (rank-deficient endpoint map differential `dV_T[w]`). We formalize all four
concrete geometric pillars on `SO(3)`:

1. **Bracket Accessibility & `SO(3)` Flow Invariance**: The generators `A = hat e₁` and
   `B = hat e₂` satisfy `[A, B] = hat e₃` and span all of `so(3)`; and any `C¹` trajectory
   `y'(t) = (A + w(t) B) y(t)` in `ℝ³` preserves `‖y(t)‖² = ‖y(0)‖²`.
2. **Singular Control `w₀ ≡ 0` & Rank-Deficient Endpoint Differential**: The drift trajectory
   `R_x(t) ∈ SO(3)` solves `R_x'(t) = (hat e₁) R_x(t)`, and the conjugated control field
   `R_x(t) (hat e₂) R_x(t)ᵀ = cos t • hat e₂ + sin t • hat e₃` has identically zero `hat e₁`
   component; hence for every `T` and continuous `δw`, the first-order endpoint variation
   `∫₀^T R_x(t) (hat e₂) R_x(t)ᵀ δw(t) dt` lies strictly in the proper 2D subspace
   `span{hat e₂, hat e₃} ⊊ so(3)`.
3. **Morse Objective `J : SO(3) → [0, 1]` with Saddle Point at `R_x(π)`**: For
   `J(Y) = (4 + 3 Y₁₁ + 2 Y₂₂ + Y₃₃) / 10`, every `Y ∈ SO(3)` satisfies `0 ≤ J(Y) ≤ 1`
   (via `4 (1 + tr Y) = (1 + tr Y)² + (Y₃₂ - Y₂₃)² + (Y₁₃ - Y₃₁)² + (Y₂₁ - Y₁₂)²`),
   with `J(I) = 1`, `J(diag(-1, -1, 1)) = 0`, and `R_x(π)` is a genuine saddle point
   (`J(R_x(π)) = 2/5`, strictly increasing along `R_x(π + θ)` and strictly decreasing along
   `R_y(θ) R_x(π)`).
4. **Trap Mechanism at the Singular Control `w₀ ≡ 0`**: At `Y_* = R_x(π)`, for every
   first-order reachable tangent direction `Ω = c₂ hat e₂ + c₃ hat e₃`, the first directional
   derivative of `J` vanishes identically while the second variation along the reachable
   subspace is strictly negative definite: `-(2 c₂² + c₃²) / 10 < 0` for `(c₂, c₃) ≠ (0, 0)`.
-/

namespace OMA.S_mo_235481

/-- Concrete `3 × 3` real matrix represented as a function `Fin 3 → Fin 3 → ℝ`. -/
abbrev Mat3 := Fin 3 → Fin 3 → ℝ

/-- Identity `3 × 3` matrix. -/
def mat3One : Mat3 := fun i j => if i = j then 1 else 0

/-- Transpose of a `3 × 3` matrix. -/
def mat3Transpose (A : Mat3) : Mat3 := fun i j => A j i

/-- Matrix multiplication on `Mat3`. -/
def mat3Mul (A B : Mat3) : Mat3 := fun i j => ∑ k : Fin 3, A i k * B k j

/-- Matrix commutator `[A, B] = A B - B A` on `Mat3`. -/
def mat3Comm (A B : Mat3) : Mat3 := fun i j => mat3Mul A B i j - mat3Mul B A i j

/-- Determinant of a `3 × 3` matrix. -/
def mat3Det (A : Mat3) : ℝ :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

/-- Membership in `SO(3)`: `Yᵀ Y = I` and `det Y = 1`. -/
def isSO3 (Y : Mat3) : Prop :=
  mat3Mul (mat3Transpose Y) Y = mat3One ∧ mat3Det Y = 1

/-- Lie algebra isomorphism `hat : ℝ³ → so(3)` mapping `(v₁, v₂, v₃)` to the skew matrix
`[[0, -v₃, v₂], [v₃, 0, -v₁], [-v₂, v₁, 0]]`. -/
def hat (v₁ v₂ v₃ : ℝ) : Mat3 := fun i j =>
  match i, j with
  | 0, 1 => -v₃
  | 0, 2 => v₂
  | 1, 0 => v₃
  | 1, 2 => -v₁
  | 2, 0 => -v₂
  | 2, 1 => v₁
  | _, _ => 0

/-- Matrix-vector action of `Mat3` on `Fin 3 → ℝ`. -/
def mat3Vec (A : Mat3) (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => ∑ j : Fin 3, A i j * y j

/-- Rotation around the `x`-axis by angle `t`: `R_x(t) = exp(t · hat e₁) ∈ SO(3)`. -/
noncomputable def rotX (t : ℝ) : Mat3 := fun i j =>
  match i, j with
  | 0, 0 => 1
  | 1, 1 => Real.cos t
  | 1, 2 => -Real.sin t
  | 2, 1 => Real.sin t
  | 2, 2 => Real.cos t
  | _, _ => 0

/-- Rotation around the `y`-axis by angle `t`: `R_y(t) = exp(t · hat e₂) ∈ SO(3)`. -/
noncomputable def rotY (t : ℝ) : Mat3 := fun i j =>
  match i, j with
  | 0, 0 => Real.cos t
  | 0, 2 => Real.sin t
  | 1, 1 => 1
  | 2, 0 => -Real.sin t
  | 2, 2 => Real.cos t
  | _, _ => 0

/-- Smooth Morse kinematic objective `J(Y) = (4 + 3 Y₁₁ + 2 Y₂₂ + Y₃₃) / 10` on `SO(3)`. -/
noncomputable def objJ (Y : Mat3) : ℝ :=
  (4 + 3 * Y 0 0 + 2 * Y 1 1 + Y 2 2) / 10

/-- Main theorem (mo-235481): Bracket accessibility, singular control rank deficiency,
Morse saddle objective on `SO(3)`, and strict negative-definite trap Hessian on the
reachable first-order subspace. -/
theorem main :
    -- Part 1: Lie-bracket generation of so(3) & norm preservation of the bilinear flow
    (mat3Comm (hat 1 0 0) (hat 0 1 0) = hat 0 0 1 ∧
      (∀ (v₁ v₂ v₃ : ℝ) (i j : Fin 3),
        hat v₁ v₂ v₃ i j =
          v₁ * hat 1 0 0 i j + v₂ * hat 0 1 0 i j + v₃ * mat3Comm (hat 1 0 0) (hat 0 1 0) i j) ∧
      (∀ (y y' : Fin 3 → ℝ → ℝ) (w : ℝ → ℝ),
        (∀ (i : Fin 3) (t : ℝ), HasDerivAt (y i) (y' i t) t) →
        (∀ (i : Fin 3) (t : ℝ),
          y' i t = mat3Vec (fun r c => hat 1 0 0 r c + w t * hat 0 1 0 r c) (fun j => y j t) i) →
        ∀ t : ℝ, ∑ i : Fin 3, (y i t) ^ 2 = ∑ i : Fin 3, (y i 0) ^ 2)) ∧
    -- Part 2: Drift trajectory R_x(t) ∈ SO(3) & singular control rank deficiency at w₀ ≡ 0
    ((∀ t : ℝ, isSO3 (rotX t)) ∧
      (∀ (t : ℝ) (i j : Fin 3),
        HasDerivAt (fun τ => rotX τ i j) (mat3Mul (hat 1 0 0) (rotX t) i j) t) ∧
      (∀ t : ℝ,
        mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) =
          hat 0 (Real.cos t) (Real.sin t)) ∧
      (∀ (T : ℝ) (dw : ℝ → ℝ),
        (∫ t in (0 : ℝ)..T,
          mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) 2 1 * dw t) = 0)) ∧
    -- Part 3: Morse objective J : SO(3) → [0, 1] with unique max/min values & saddle at R_x(π)
    ((∀ Y : Mat3, isSO3 Y → 0 ≤ objJ Y ∧ objJ Y ≤ 1) ∧
      objJ mat3One = 1 ∧
      objJ (mat3Mul (rotX Real.pi) (rotY Real.pi)) = 0 ∧
      objJ (rotX Real.pi) = 2 / 5 ∧
      (∀ θ : ℝ, Real.cos θ < 1 → objJ (rotX Real.pi) < objJ (rotX (Real.pi + θ))) ∧
      (∀ θ : ℝ, Real.cos θ < 1 → objJ (mat3Mul (rotY θ) (rotX Real.pi)) < objJ (rotX Real.pi))) ∧
    -- Part 4: Trap mechanism at singular control w₀ ≡ 0: zero 1st variation & strict negative 2nd variation
    (∀ (c₂ c₃ : ℝ),
      let Ω := hat 0 c₂ c₃
      let Ystar := rotX Real.pi
      HasDerivAt (fun ε => objJ (fun i j => Ystar i j + ε * mat3Mul Ω Ystar i j)) 0 0 ∧
      (3 * mat3Mul (mat3Mul Ω Ω) Ystar 0 0 +
       2 * mat3Mul (mat3Mul Ω Ω) Ystar 1 1 +
       mat3Mul (mat3Mul Ω Ω) Ystar 2 2) / 10 = -(2 * c₂ ^ 2 + c₃ ^ 2) / 10 ∧
      ((c₂ ≠ 0 ∨ c₃ ≠ 0) →
        (3 * mat3Mul (mat3Mul Ω Ω) Ystar 0 0 +
         2 * mat3Mul (mat3Mul Ω Ω) Ystar 1 1 +
         mat3Mul (mat3Mul Ω Ω) Ystar 2 2) / 10 < 0)) := by
  sorry

end OMA.S_mo_235481
