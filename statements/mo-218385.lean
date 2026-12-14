import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Tensor product permanence of property Gamma on elementary tensors

Source: https://mathoverflow.net/questions/218385 (question body defining property Gamma and
first comment on the question noting that tensoring a II₁ factor with a factor having
property Gamma yields a factor with property Gamma).
Credit: @yhay81

Following the question body, for a *-ring `M` with a functional `τ : M → ℂ`, we define the
2-norm `‖a‖₂ = Real.sqrt (τ (star a * a)).re` and say that `y ∈ M` is a trace-zero unitary if
`star y * y = 1`, `y * star y = 1`, and `τ y = 0`. We say `(M, τ)` has property Gamma if for
every `ε > 0` and finite family `x : Fin n → M`, there is a trace-zero unitary `y ∈ M` with
`∑ i, ‖x i * y - y * x i‖₂ < ε`.

Given *-rings `A, B, C` with *-preserving ring homomorphisms `ιA : A →+* C`, `ιB : B →+* C`
whose images commute and a product trace `τC (ιA a * ιB b) = τA a * τB b` where `τA 1 = 1`
and `τA (star a * a)`, `τB (star b * b)` are nonnegative reals, we state that:
1. If `y ∈ B` is a trace-zero unitary, then `ιB y ∈ C` is a trace-zero unitary commuting with
   `ιA a` and satisfying `‖(ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b)‖₂ = ‖a‖₂ * ‖b * y - y * b‖₂`.
2. If `(B, τB)` has property Gamma, then for every `ε > 0` and finite family of elementary
   tensors `ιA (a i) * ιB (b i)`, there exists a trace-zero unitary `z ∈ C` with
   `∑ i, ‖(ιA (a i) * ιB (b i)) * z - z * (ιA (a i) * ιB (b i))‖₂ < ε`.

Not stated here: the full von Neumann tensor product completion from elementary tensors to
all elements of `A ⊗̄ B`, and the existence of infinitely many non-isomorphic II₁ factors
with property Gamma (the question's main query).
-/

namespace OMA.S_mo_218385

/-- The `L²`-norm `‖a‖₂ = (Re τ(a* a))^{1/2}` associated to a functional `τ : M → ℂ`. -/
noncomputable def l2Norm {M : Type*} [Mul M] [Star M] (τ : M → ℂ) (a : M) : ℝ :=
  Real.sqrt (τ (star a * a)).re

/-- An element `y` is a trace-zero unitary if `y* y = 1`, `y y* = 1`, and `τ y = 0`. -/
def IsTraceZeroUnitary {M : Type*} [Mul M] [One M] [Star M] (τ : M → ℂ) (y : M) : Prop :=
  star y * y = 1 ∧ y * star y = 1 ∧ τ y = 0

/-- Property Gamma for a *-ring `M` with functional `τ : M → ℂ`. -/
def HasPropertyGamma (M : Type*) [Ring M] [StarRing M] (τ : M → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → M) (ε : ℝ), 0 < ε →
    ∃ y : M, IsTraceZeroUnitary τ y ∧
      ∑ i : Fin n, l2Norm τ (x i * y - y * x i) < ε

theorem main :
    ∀ (A B C : Type) [Ring A] [StarRing A] [Ring B] [StarRing B] [Ring C] [StarRing C]
      (τA : A → ℂ) (τB : B → ℂ) (τC : C → ℂ)
      (ιA : A →+* C) (ιB : B →+* C),
      (∀ a, ιA (star a) = star (ιA a)) →
      (∀ b, ιB (star b) = star (ιB b)) →
      (∀ a b, ιA a * ιB b = ιB b * ιA a) →
      τA 1 = 1 →
      (∀ a b, τC (ιA a * ιB b) = τA a * τB b) →
      (∀ a, 0 ≤ (τA (star a * a)).re ∧ (τA (star a * a)).im = 0) →
      (∀ b, 0 ≤ (τB (star b * b)).re ∧ (τB (star b * b)).im = 0) →
      (∀ y, IsTraceZeroUnitary τB y →
        IsTraceZeroUnitary τC (ιB y) ∧
        (∀ a, ιA a * ιB y = ιB y * ιA a) ∧
        (∀ a b, l2Norm τC ((ιA a * ιB b) * ιB y - ιB y * (ιA a * ιB b)) =
          l2Norm τA a * l2Norm τB (b * y - y * b))) ∧
      (HasPropertyGamma B τB →
        ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B) (ε : ℝ), 0 < ε →
          ∃ z : C, IsTraceZeroUnitary τC z ∧
            ∑ i : Fin n, l2Norm τC ((ιA (a i) * ιB (b i)) * z - z * (ιA (a i) * ιB (b i))) < ε) := by
  sorry

end OMA.S_mo_218385
