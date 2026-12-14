import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic

/-!
# p-adic Whittaker Functions on SL_2: Change of Variables, Iwasawa Shell Decomposition, and Crystal Sum Formula (MO 207825)

Formalization of both questions on `p`-adic spherical Whittaker functions for `SL_2`:

1. **Change of Variables in the Whittaker Integral**:
   For any field `F`, `a ≠ 0`, `u ∈ F`, and `y = -(a⁻¹ ^ 2) * u`, the exact
   `SL_2(F)` matrix factorization
   `w_0 · U(u) · t(a) = t(a⁻¹) · Ū(y) · w_0`
   together with the torus conjugation identity
   `t(a⁻¹) · Ū(y) · t(a) = Ū(-u) = w_0 · U(u) · w_0⁻¹`
   and bijectivity of `u ↦ -(a⁻¹ ^ 2) * u` explains the change of variables
   from `∫_U f^0(w_0 u t_λ) ψ⁻¹(u) du` to `∫_{Ū} f^0(ū) ψ̄⁻¹(t_λ ū t_λ⁻¹) dū`.
2. **Iwasawa Decomposition & Shell Constancy on `SL_2`**:
   For every `x ≠ 0`,
   `Ū(x) = [[1, 0], [x, 1]] = [[x⁻¹, 1], [0, x]] · [[0, -1], [1, x⁻¹]] = B(x⁻¹, x) · K(x)`
   with both factors in `SL_2(F)`. Consequently, any left `(B, χ)`-equivariant,
   right `SL_2(O_F)`-invariant spherical function `f^0` satisfies `f^0(Ū(x)) = f^0(I)`
   for `x ∈ O_F` and `f^0(Ū(x)) = χ(x⁻¹) * f^0(I)` for `x⁻¹ ∈ O_F` (constant on shells).
3. **Shell-by-Shell Casselman–Shalika & Crystal Sum Formula**:
   Summing the unramified character integrals over the shells `k = 0, 1, ..., 2n + 1`
   yields `shellWhittaker q z n = (1 - q⁻¹ * z) * ∑_{k=0}^{2n} z^k`, the closed form
   `(1 - z) * shellWhittaker q z n = (1 - q⁻¹ * z) * (1 - z^(2n+1))`, and the
   `SL_2` crystal character identity
   `α^(2n) * shellWhittaker q (α⁻² ) n = (1 - q⁻¹ * α⁻²) * ∑_{k=0}^{2n} α^(2n-k) * α^(-k)`.
-/

namespace OMA.S_mo_207825

/-- Concrete `2 × 2` matrices over `F`. -/
abbrev Mat2 (F : Type) : Type := Fin 2 → Fin 2 → F

/-- Matrix multiplication on `Mat2 F`. -/
def matMul {F : Type} [Field F] (A B : Mat2 F) : Mat2 F :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- Determinant on `Mat2 F`. -/
def matDet {F : Type} [Field F] (A : Mat2 F) : F :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

/-- Identity matrix `I ∈ SL_2(F)`. -/
def matId {F : Type} [Field F] : Mat2 F :=
  fun i j => if i = j then 1 else 0

/-- Weyl element `w_0 = [[0, -1], [1, 0]] ∈ SL_2(F)`. -/
def slW0 {F : Type} [Field F] : Mat2 F :=
  fun i j => if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- Inverse Weyl element `w_0⁻¹ = [[0, 1], [-1, 0]] ∈ SL_2(F)`. -/
def slW0Inv {F : Type} [Field F] : Mat2 F :=
  fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Upper unipotent matrix `U(u) = [[1, u], [0, 1]] ∈ SL_2(F)`. -/
def slUpper {F : Type} [Field F] (u : F) : Mat2 F :=
  fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then u else 0

/-- Opposite (lower) unipotent matrix `Ū(y) = [[1, 0], [y, 1]] ∈ SL_2(F)`. -/
def slLower {F : Type} [Field F] (y : F) : Mat2 F :=
  fun i j => if i = j then 1 else if i = 1 ∧ j = 0 then y else 0

/-- Diagonal torus matrix `t(a) = [[a, 0], [0, a⁻¹]] ∈ SL_2(F)`. -/
def slDiag {F : Type} [Field F] (a : F) : Mat2 F :=
  fun i j => if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then a⁻¹ else 0

/-- Borel matrix `B(a, u) = t(a) · U(u) = [[a, a * u], [0, a⁻¹]]`. -/
def slBorel {F : Type} [Field F] (a u : F) : Mat2 F :=
  matMul (slDiag a) (slUpper u)

/-- Right Iwasawa factor `K(x) = [[0, -1], [1, x⁻¹]] ∈ SL_2(F)`. -/
def iwasawaK {F : Type} [Field F] (x : F) : Mat2 F :=
  fun i j =>
    if i = 0 ∧ j = 1 then -1
    else if i = 1 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then x⁻¹
    else 0

/-- Shell-by-shell `SL_2` Whittaker sum over `k = 0, 1, ..., 2n + 1`. -/
def shellWhittaker {F : Type} [Field F] (q z : F) (n : Nat) : F :=
  1 + (∑ k ∈ Finset.range (2 * n), (1 - q⁻¹) * z ^ (k + 1)) - q⁻¹ * z ^ (2 * n + 1)

/-- `SL_2` crystal character sum `∑_{k=0}^{2n} α^(2n - k) * α^(-k)`. -/
def sl2CrystalSum {F : Type} [Field F] (α : F) (n : Nat) : F :=
  ∑ k ∈ Finset.range (2 * n + 1), α ^ (2 * n - k) * (α⁻¹) ^ k

/--
**Main Theorem (MO 207825 / p-adic Whittaker Functions on `SL_2`)**:
For every field `F`:
1. **Change of Variables**: For every `a u : F` with `a ≠ 0` and `y = -(a⁻¹ ^ 2) * u`,
   all matrices lie in `SL_2(F)`, `w_0 · w_0⁻¹ = I = w_0⁻¹ · w_0`,
   `w_0 · U(u) · t(a) = t(a⁻¹) · Ū(y) · w_0`,
   `t(a⁻¹) · Ū(y) · t(a) = Ū(-u) = w_0 · U(u) · w_0⁻¹`, and `-(a ^ 2) * y = u`.
2. **Iwasawa Decomposition & Shell Constancy**: For every `x ≠ 0`,
   `Ū(x) = B(x⁻¹, x) · K(x)` with both factors in `SL_2(F)`, and any left
   `(B, χ)`-equivariant, right `SL_2(O)`-invariant spherical function `f0`
   satisfies `f0 (Ū(x)) = f0 I` when `x ∈ O` and `f0 (Ū(x)) = χ(x⁻¹) * f0 I`
   when `x⁻¹ ∈ O`.
3. **Casselman–Shalika & Crystal Sum Formula**: For all `q z : F` and `n : Nat`,
   `shellWhittaker q z n = (1 - q⁻¹ * z) * ∑_{k=0}^{2n} z^k`,
   `(1 - z) * shellWhittaker q z n = (1 - q⁻¹ * z) * (1 - z^(2n + 1))`, and
   for `α ≠ 0`, `α^(2n) * shellWhittaker q (α⁻¹ ^ 2) n = (1 - q⁻¹ * α⁻¹ ^ 2) * sl2CrystalSum α n`.
-/
theorem main :
    ∀ (F : Type) [Field F],
      (∀ (a u : F), a ≠ 0 →
        let y := -(a⁻¹ ^ 2) * u
        matDet (slW0 (F := F)) = 1 ∧
        matDet (slUpper u) = 1 ∧
        matDet (slLower y) = 1 ∧
        matDet (slDiag a) = 1 ∧
        matMul (slW0 (F := F)) slW0Inv = matId ∧
        matMul slW0Inv (slW0 (F := F)) = matId ∧
        matMul (matMul slW0 (slUpper u)) (slDiag a) =
          matMul (matMul (slDiag a⁻¹) (slLower y)) slW0 ∧
        matMul (matMul (slDiag a⁻¹) (slLower y)) (slDiag a) = slLower (-u) ∧
        matMul (matMul slW0 (slUpper u)) slW0Inv = slLower (-u) ∧
        -(a ^ 2) * y = u) ∧
      (∀ (x : F), x ≠ 0 →
        matDet (slBorel x⁻¹ x) = 1 ∧
        matDet (iwasawaK x) = 1 ∧
        slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) ∧
        ∀ (inO : F → Prop) (χ : F → F) (f0 : Mat2 F → F),
          inO 0 → inO 1 → inO (-1) →
          (∀ a u g, a ≠ 0 → f0 (matMul (slBorel a u) g) = χ a * f0 g) →
          (∀ g k, matDet k = 1 → (∀ i j, inO (k i j)) → f0 (matMul g k) = f0 g) →
          (inO x → f0 (slLower x) = f0 matId) ∧
          (inO x⁻¹ → f0 (slLower x) = χ x⁻¹ * f0 matId)) ∧
      (∀ (q z : F) (n : Nat),
        shellWhittaker q z n = (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) ∧
        (1 - z) * shellWhittaker q z n = (1 - q⁻¹ * z) * (1 - z ^ (2 * n + 1)) ∧
        ∀ (α : F), α ≠ 0 →
          α ^ (2 * n) * shellWhittaker q ((α⁻¹) ^ 2) n =
            (1 - q⁻¹ * (α⁻¹) ^ 2) * sl2CrystalSum α n) := by
  sorry

end OMA.S_mo_207825
