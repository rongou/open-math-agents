import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic

/-!
# Degeneration of `ℙ¹ × ℙ¹` (a coadjoint orbit) to the Hirzebruch surface `𝔽₂`

Source: https://mathoverflow.net/questions/288070

Credit: @yhay81

The question asks whether the central fiber `X_0` of a flat projective degeneration whose
general fibers `X_t` (`t ≠ 0`) are biholomorphic to coadjoint orbits must itself be
biholomorphic to a coadjoint orbit (homogeneous space).

As shown in the posted answer, the answer is no: the rank-2 vector bundle `ℰ_t` on `ℙ¹`
with transition matrix `M_t(z) = ![![z⁻¹, t], ![0, z]]` on `U_0 ∩ U_1 = Spec ℂ[z, z⁻¹]`
gives a flat family of Hirzebruch surfaces `X_t = ℙ(ℰ_t)` whose general fibers (`t ≠ 0`)
are trivial (`ℰ_t ≃ 𝒪 ⊕ 𝒪`, so `X_t ≃ ℙ¹ × ℙ¹`, a coadjoint orbit of `SU(2)²`) while the
central fiber (`t = 0`) is `X_0 = ℙ(𝒪(1) ⊕ 𝒪(-1)) = 𝔽₂`, which contains a unique
exceptional curve `C_0` of self-intersection `-2` and hence is not homogeneous.

We formalize both halves of this counterexample:
1. **Flat degeneration `ℙ¹ × ℙ¹ ⇝ 𝔽₂`:** For every `t ≠ 0` in `ℂ`, the transition matrix
   `M_t(z) = ![![T(-1), C t], ![0, T 1]]` over `ℂ[T;T⁻¹]` factors as `A(z)⁻¹ * B(z⁻¹)` with
   `A(z) ∈ GL_2(ℂ[z])` (supported in `n ≥ 0`, unit determinant) and `B(z⁻¹) ∈ GL_2(ℂ[z⁻¹])`
   (supported in `n ≤ 0`, unit determinant), so `ℰ_t ≃ 𝒪 ⊕ 𝒪` for all `t ≠ 0`.
2. **Non-homogeneity obstruction on `𝔽₂`:** On `N¹(𝔽₂) = ℤ × ℤ` in basis `(F, C_0)` with
   intersection pairing `interF2 (a₁, b₁) (a₂, b₂) = a₁ b₂ + b₁ a₂ - 2 b₁ b₂` and effective
   cone `{(a, b) | 0 ≤ a ∧ 0 ≤ b}`, the class `C_0 = (0, 1)` is the unique primitive
   effective class with negative self-intersection, and therefore every bijection
   `φ : ℤ × ℤ → ℤ × ℤ` preserving `interF2` and the effective cone must fix `C_0`.
   By contrast, on `N¹(ℙ¹ × ℙ¹)` (`interF0 (a₁, b₁) (a₂, b₂) = a₁ b₂ + b₁ a₂`), every
   effective class has nonnegative self-intersection.
-/

namespace OMA.S_mo_288070

open LaurentPolynomial

/-- Laurent polynomials supported in `n ≥ 0` (i.e., `ℂ[z]`). -/
def IsPosLaurent (p : ℂ[T;T⁻¹]) : Prop :=
  ∀ n : ℤ, n < 0 → p.coeff n = 0

/-- Laurent polynomials supported in `n ≤ 0` (i.e., `ℂ[z⁻¹]`). -/
def IsNegLaurent (p : ℂ[T;T⁻¹]) : Prop :=
  ∀ n : ℤ, 0 < n → p.coeff n = 0

/-- Transition matrix of the rank-2 bundle `ℰ_t` on `ℙ¹` (`t ≠ 0` gives `𝒪 ⊕ 𝒪`, `t = 0` gives `𝒪(1) ⊕ 𝒪(-1)`). -/
noncomputable def transMat (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹] :=
  ![![T (-1), C t], ![0, T 1]]

/-- Intersection pairing on `N¹(𝔽₂) = ℤ × ℤ` in basis `(F, C_0)`: `F² = 0, F·C_0 = 1, C_0² = -2`. -/
def interF2 (x y : ℤ × ℤ) : ℤ :=
  x.1 * y.2 + x.2 * y.1 - 2 * x.2 * y.2

/-- Intersection pairing on `N¹(ℙ¹ × ℙ¹) = ℤ × ℤ` in basis `(H_1, H_2)`: `H_1² = H_2² = 0, H_1·H_2 = 1`. -/
def interF0 (x y : ℤ × ℤ) : ℤ :=
  x.1 * y.2 + x.2 * y.1

/-- Effective cone `ℤ_{≥0} × ℤ_{≥0}` in `N¹`. -/
def IsEff (x : ℤ × ℤ) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2

/-- An indecomposable (irreducible) element of the effective cone `ℤ_{≥0} × ℤ_{≥0}`:
nonzero effective and not a sum of two nonzero effective classes. -/
def IsIndecomposableEff (x : ℤ × ℤ) : Prop :=
  IsEff x ∧ x ≠ (0, 0) ∧
    ∀ y z : ℤ × ℤ, IsEff y → IsEff z → x = (y.1 + z.1, y.2 + z.2) → y = (0, 0) ∨ z = (0, 0)

theorem main :
    (∀ t : ℂ, t ≠ 0 →
      ∃ A B : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹],
        (∀ i j, IsPosLaurent (A i j)) ∧
        (∀ i j, IsNegLaurent (B i j)) ∧
        (∃ cA : ℂ, cA ≠ 0 ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = C cA) ∧
        (∃ cB : ℂ, cB ≠ 0 ∧ B 0 0 * B 1 1 - B 0 1 * B 1 0 = C cB) ∧
        A * transMat t = B) ∧
    (∀ x : ℤ × ℤ, IsIndecomposableEff x → interF2 x x < 0 → x = (0, 1)) ∧
    (∀ φ : (ℤ × ℤ) ≃+ (ℤ × ℤ),
      (∀ x y, interF2 (φ x) (φ y) = interF2 x y) →
      (∀ x, IsEff (φ x) ↔ IsEff x) →
      φ (0, 1) = (0, 1)) ∧
    (∀ x : ℤ × ℤ, IsEff x → 0 ≤ interF0 x x) := by
  sorry

end OMA.S_mo_288070
