import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# MathOverflow 331595: Stationary phase method and fermionic Gaussian integrals on supermanifolds

Formalizes the core theorem of Answer 1 to MathOverflow question 331595 on the purely odd
supermanifold `ℝ^{0|n}` (represented by the exterior/Grassmann algebra `Λ(ℝ^n)` with Berezin
integral extracting the top-degree coefficient):

1. **Nilpotency / exactness of the Taylor expansion**: for any `2m × 2m` matrix `A`, the
   degree-2 fermionic quadratic form `ω_A = ∑_{i < j} A_{ij} x_i ∧ x_j` satisfies
   `ω_A^{m+1} = 0`, so `exp(ω_A) = ∑_{k=0}^m (1/k!) ω_A^k` is exact.
2. **Berezin integral of the fermionic Gaussian**: `∫ exp(ω_A) d^{2m}x = (1/m!) ∫ ω_A^m d^{2m}x`.
3. **Translation invariance (integration by parts)**: `∫ (∂_{x_i} f) d^n x = 0` for all `f`
   and all odd coordinates `x_i`.
4. **Pfaffian identity**: for every `2 × 2` and `4 × 4` skew-symmetric matrix `A` (`Aᵀ = -A`),
   the Berezin Gaussian integral `∫ exp(ω_A) d^{2m}x` equals the Pfaffian `Pf(A)` and satisfies
   `(∫ exp(ω_A) d^{2m}x)^2 = det(A)`.

Credit: @yhay81
-/

namespace OMA.S_mo_331595

/-- Functions on the purely odd supermanifold `ℝ^{0|n}` (the Grassmann algebra `Λ(ℝ^n)`
represented in the standard monomial basis `e_S` for `S ⊆ Fin n`). -/
abbrev Grassmann (n : ℕ) : Type := Finset (Fin n) → ℝ

/-- Sign `(-1)^{#{(a, b) ∈ S × T | b < a}}` for reordering `e_S ∧ e_T`. -/
def signST {n : ℕ} (S T : Finset (Fin n)) : ℝ :=
  (-1 : ℝ) ^ ((S ×ˢ T).filter (fun p => p.2 < p.1)).card

/-- Unit element `1 = e_∅` in `Λ(ℝ^n)`. -/
def grassmannOne (n : ℕ) : Grassmann n :=
  fun S => if S = ∅ then 1 else 0

/-- Exterior (wedge) product on `Λ(ℝ^n)`. -/
def wedge {n : ℕ} (f g : Grassmann n) : Grassmann n :=
  fun U => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
    if Disjoint S T ∧ S ∪ T = U then signST S T * f S * g T else 0

/-- Powers of an element of `Λ(ℝ^n)`. -/
def grassmannPow {n : ℕ} (f : Grassmann n) : ℕ → Grassmann n
  | 0 => grassmannOne n
  | k + 1 => wedge f (grassmannPow f k)

/-- The Berezin integral `∫ f(x) d^n x` (coefficient of the top monomial `x_1 ∧ ... ∧ x_n`). -/
def berezin {n : ℕ} (f : Grassmann n) : ℝ :=
  f Finset.univ

/-- Odd partial derivative `∂/∂x_i` on `Λ(ℝ^n)`. -/
def oddDeriv {n : ℕ} (i : Fin n) (f : Grassmann n) : Grassmann n :=
  fun S => if i ∈ S then 0 else (-1 : ℝ) ^ (S.filter (fun j => j < i)).card * f (insert i S)

/-- Fermionic quadratic form `ω_A = ∑_{i < j} A_{ij} x_i ∧ x_j` in `Λ(ℝ^{2m})`. -/
def quadForm {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : Grassmann (2 * m) :=
  fun S => ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    if i < j ∧ S = {i, j} then A i j else 0

/-- Exact fermionic exponential `exp(f) = ∑_{k=0}^m (1/k!) f^k` in `Λ(ℝ^{2m})`. -/
noncomputable def grassmannExp {m : ℕ} (f : Grassmann (2 * m)) : Grassmann (2 * m) :=
  fun S => ∑ k ∈ Finset.range (m + 1), (1 / (Nat.factorial k : ℝ)) * grassmannPow f k S

theorem main :
    (∀ (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
      grassmannPow (quadForm A) (m + 1) = 0) ∧
    (∀ (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
      berezin (grassmannExp (quadForm A)) =
        (1 / (Nat.factorial m : ℝ)) * berezin (grassmannPow (quadForm A) m)) ∧
    (∀ (n : ℕ) (i : Fin n) (f : Grassmann n),
      berezin (oddDeriv i f) = 0) ∧
    (∀ (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ), A.transpose = -A →
      berezin (grassmannExp (quadForm A)) = A 0 1 ∧
      (berezin (grassmannExp (quadForm A))) ^ 2 = A.det) ∧
    (∀ (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ), A.transpose = -A →
      berezin (grassmannExp (quadForm A)) =
        A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 ∧
      (berezin (grassmannExp (quadForm A))) ^ 2 = A.det) := by
  sorry

end OMA.S_mo_331595
