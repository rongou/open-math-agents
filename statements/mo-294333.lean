import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Green's second identity for variable-coefficient elliptic operators

Source: https://mathoverflow.net/questions/294333
Credit: @yhay81

The question asks to verify Statement 1 for the variable-coefficient elliptic
operator `L w = div(Λ grad w) - a w` with real symmetric matrix `Λ(x)`:
1. Pointwise in `ℝ^n`: whenever `Λ(x)` is symmetric,
   `v (L u) - u (L v) = div(v Λ grad u - u Λ grad v)` because the quadratic
   cross-terms `⟨grad v, Λ grad u⟩` and `⟨grad u, Λ grad v⟩` cancel by
   symmetry of `Λ(x)` and the zeroth-order terms cancel identically.
2. In 1D on `[a, b]` for the Sturm-Liouville operator `L w = (λ w')' - q w`,
   `∫ x in a..b, (v L u - u L v) = (v λ u' - u λ v')|_a^b`.
-/

open MeasureTheory

namespace OMA.S_mo_294333

/-- Coordinate partial derivative `∂_i f(x)` on `Fin n → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- Divergence `∑_i ∂_i F_i(x)` of a vector field on `Fin n → ℝ`. -/
noncomputable def divOp {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialDeriv i (fun y => F y i) x

/-- Flux vector field `(Λ grad w)_i(x) = ∑_j Λ_{ij}(x) ∂_j w(x)`. -/
noncomputable def flux {n : ℕ} (Λ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (w : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, Λ x i j * partialDeriv j w x

/-- Elliptic operator `L w = div(Λ grad w) - a w`. -/
noncomputable def ellipticOp {n : ℕ} (Λ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (a w : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  divOp (flux Λ w) x - a x * w x

theorem main :
    (∀ (n : ℕ) (Λ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (a u v : (Fin n → ℝ) → ℝ)
      (x : Fin n → ℝ),
      (Λ x).IsSymm →
      (∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => u (Function.update x i t)) (x i)) →
      (∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => v (Function.update x i t)) (x i)) →
      (∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => flux Λ u (Function.update x i t) i) (x i)) →
      (∀ i : Fin n, DifferentiableAt ℝ (fun t : ℝ => flux Λ v (Function.update x i t) i) (x i)) →
      v x * ellipticOp Λ a u x - u x * ellipticOp Λ a v x =
        divOp (fun y i => v y * flux Λ u y i - u y * flux Λ v y i) x) ∧
    (∀ (a b : ℝ) (u v lam q : ℝ → ℝ),
      (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ u x) →
      (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ v x) →
      (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun t => lam t * deriv u t) x) →
      (∀ x ∈ Set.uIcc a b, DifferentiableAt ℝ (fun t => lam t * deriv v t) x) →
      IntervalIntegrable
        (fun x => v x * (deriv (fun t => lam t * deriv u t) x - q x * u x) -
          u x * (deriv (fun t => lam t * deriv v t) x - q x * v x))
        volume a b →
      ∫ x in a..b,
        (v x * (deriv (fun t => lam t * deriv u t) x - q x * u x) -
          u x * (deriv (fun t => lam t * deriv v t) x - q x * v x)) =
        (v b * (lam b * deriv u b) - u b * (lam b * deriv v b)) -
        (v a * (lam a * deriv u a) - u a * (lam a * deriv v a))) := by
  sorry

end OMA.S_mo_294333
