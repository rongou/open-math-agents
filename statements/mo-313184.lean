import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace OMA.S_mo_313184

/-- Multiplication in the 3-dimensional local non-selfinjective algebra `A = ℚ[x, y]/(x², xy, y²)`
    with basis `e₀ = 1`, `e₁ = x`, `e₂ = y`. -/
def algMul (a b : Fin 3 → ℚ) : Fin 3 → ℚ
  | 0 => a 0 * b 0
  | 1 => a 0 * b 1 + a 1 * b 0
  | 2 => a 0 * b 2 + a 2 * b 0

/-- Multiplicative unit `1 = e₀` in `A`. -/
def algOne : Fin 3 → ℚ
  | 0 => 1
  | _ => 0

/-- Matrix multiplication for `m × n` and `n × p` rational matrices. -/
def matMul (m n p : ℕ) (M : Fin m → Fin n → ℚ) (N : Fin n → Fin p → ℚ) :
    Fin m → Fin p → ℚ :=
  fun i k => ∑ j : Fin n, M i j * N j k

/-- An `A`-module structure on `ℚ^m` is given by two matrices `(X, Y)` satisfying
    `X² = XY = YX = Y² = 0`. -/
def isRadSqZeroMod (m : ℕ) (X Y : Fin m → Fin m → ℚ) : Prop :=
  matMul m m m X X = 0 ∧ matMul m m m X Y = 0 ∧
  matMul m m m Y X = 0 ∧ matMul m m m Y Y = 0

/-- An `A`-module homomorphism `F : (ℚ^m, X₁, Y₁) → (ℚ^n, X₂, Y₂)`. -/
def isModHom (m n : ℕ) (X₁ Y₁ : Fin m → Fin m → ℚ) (X₂ Y₂ : Fin n → Fin n → ℚ)
    (F : Fin n → Fin m → ℚ) : Prop :=
  matMul n m m F X₁ = matMul n n m X₂ F ∧ matMul n m m F Y₁ = matMul n n m Y₂ F

/-- Retract (direct summand) relation: `M` is a direct summand of `T` via `ι : M → T` and
    `π : T → M` with `π ∘ ι = id`. -/
def isDirectSummand (m t : ℕ) (X_M Y_M : Fin m → Fin m → ℚ) (X_T Y_T : Fin t → Fin t → ℚ) :
    Prop :=
  ∃ (ι : Fin t → Fin m → ℚ) (π : Fin m → Fin t → ℚ),
    isModHom m t X_M Y_M X_T Y_T ι ∧
    isModHom t m X_T Y_T X_M Y_M π ∧
    matMul m t m π ι = (fun i j => if i = j then 1 else 0)

/-- Vanishing of `Ext¹_A(M, N)` in `mod A`: every cocycle `(C_X, C_Y)` defining an extension
    `0 → N → E → M → 0` splits via a section `S : M → N`. -/
def Ext1Zero (m n : ℕ) (X_M Y_M : Fin m → Fin m → ℚ) (X_N Y_N : Fin n → Fin n → ℚ) : Prop :=
  ∀ (C_X C_Y : Fin n → Fin m → ℚ),
    (matMul n n m X_N C_X + matMul n m m C_X X_M = 0) →
    (matMul n n m X_N C_Y + matMul n m m C_X Y_M = 0) →
    (matMul n n m Y_N C_X + matMul n m m C_Y X_M = 0) →
    (matMul n n m Y_N C_Y + matMul n m m C_Y Y_M = 0) →
    ∃ S : Fin n → Fin m → ℚ,
      C_X = matMul n m m S X_M - matMul n n m X_N S ∧
      C_Y = matMul n m m S Y_M - matMul n n m Y_N S

/-- Action of `x` on the regular (projective) module `A` (`x · 1 = x`). -/
def X_A : Fin 3 → Fin 3 → ℚ
  | 1, 0 => 1
  | _, _ => 0

/-- Action of `y` on the regular (projective) module `A` (`y · 1 = y`). -/
def Y_A : Fin 3 → Fin 3 → ℚ
  | 2, 0 => 1
  | _, _ => 0

/-- Action of `x` on the injective cogenerator `D(A)` (`x · x* = 1*`). -/
def X_I : Fin 3 → Fin 3 → ℚ
  | 0, 1 => 1
  | _, _ => 0

/-- Action of `y` on the injective cogenerator `D(A)` (`y · y* = 1*`). -/
def Y_I : Fin 3 → Fin 3 → ℚ
  | 0, 2 => 1
  | _, _ => 0

/-- Obstruction to cluster-tilting objects for local non-selfinjective algebras (MO 313184):
    For `A = ℚ[x, y]/(x², xy, y²)`:
    1. `A` is a commutative, associative, local algebra (every element with `a 0 ≠ 0` is
       invertible; elements with `a 0 = 0` square to `0`), and `A, D(A)` are `A`-modules.
    2. `A` is non-selfinjective: there is no `A`-module isomorphism `A ≅ D(A)`.
    3. `A` is projective (`Ext¹_A(A, N) = 0` for all `N`) and `D(A)` is injective
       (`Ext¹_A(M, D(A)) = 0` for all `M`).
    4. `Ext¹_A(D(A), A) ≠ 0`: there is a non-split extension `0 → A → E → D(A) → 0`.
    5. Consequently, no `A`-module `T` containing both `A` and `D(A)` as direct summands
       (as required of any cluster-tilting object) can be rigid (`Ext¹_A(T, T) = 0`). -/
theorem main :
    ((∀ a b c : Fin 3 → ℚ,
        algMul (algMul a b) c = algMul a (algMul b c) ∧
        algMul a b = algMul b a ∧
        algMul algOne a = a) ∧
     (∀ a : Fin 3 → ℚ, a 0 ≠ 0 → ∃ b : Fin 3 → ℚ, algMul a b = algOne) ∧
     (∀ a b : Fin 3 → ℚ, a 0 = 0 → b 0 = 0 → algMul a b = 0) ∧
     isRadSqZeroMod 3 X_A Y_A ∧
     isRadSqZeroMod 3 X_I Y_I) ∧
    (∀ (F G : Fin 3 → Fin 3 → ℚ),
      isModHom 3 3 X_A Y_A X_I Y_I F →
      matMul 3 3 3 G F ≠ (fun i j => if i = j then 1 else 0)) ∧
    (∀ (n : ℕ) (X_N Y_N : Fin n → Fin n → ℚ),
      isRadSqZeroMod n X_N Y_N → Ext1Zero 3 n X_A Y_A X_N Y_N) ∧
    (∀ (m : ℕ) (X_M Y_M : Fin m → Fin m → ℚ),
      isRadSqZeroMod m X_M Y_M → Ext1Zero m 3 X_M Y_M X_I Y_I) ∧
    (¬ Ext1Zero 3 3 X_I Y_I X_A Y_A) ∧
    (∀ (t : ℕ) (X_T Y_T : Fin t → Fin t → ℚ),
      isDirectSummand 3 t X_A Y_A X_T Y_T →
      isDirectSummand 3 t X_I Y_I X_T Y_T →
      ¬ Ext1Zero t t X_T Y_T X_T Y_T) := by
  sorry

end OMA.S_mo_313184
