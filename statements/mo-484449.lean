import Mathlib

/-!
# Minimum Hessian extension
https://mathoverflow.net/questions/484449

An exact dual formula for every trace, including traces with infinite cost.
Use any surface measure μ on ambient space (in particular restricted
(n-1)-dimensional Hausdorff measure). The set M need not be closed.
Choose any classical regularity k ≥ 2, including smooth extensions.
The tests are linear loads on functions on M, calibrated once for all data
by an inequality on unconstrained ambient functions. Only evaluation at f
depends on the prescribed data. The matrix entries are flattened into a
Euclidean vector, so its norm is the Frobenius norm.
-/

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace OMA.S_mo_484449

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)
variable {n : ℕ}

def hess (g : E n → ℝ) (x : E n) : Mat n :=
  WithLp.toLp 2 fun ij : Fin n × Fin n =>
    fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single ij.1 1) (EuclideanSpace.single ij.2 1)

def energy (μ : Measure (E n)) (g : E n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (∑ ij : Fin n × Fin n, (hess g x ij) ^ 2) ∂μ

def test (M : Set (E n)) (μ : Measure (E n)) (k : WithTop ℕ∞)
    (L : (M → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ g : E n → ℝ, ContDiff ℝ k g →
    ENNReal.ofReal ((L (fun x => g x)) ^ 2) ≤ energy μ g

theorem main :
    ∀ {n : ℕ} (M : Set (E n)) (μ : Measure (E n)) (k : WithTop ℕ∞) (_hk : 2 ≤ k)
    (f : M → ℝ),
    (⨅ g : E n → ℝ, ⨅ _ : ContDiff ℝ k g, ⨅ _ : (fun x : M => g x) = f, energy μ g) =
    ⨆ L : (M → ℝ) →ₗ[ℝ] ℝ, ⨆ _ : test M μ k L, ENNReal.ofReal ((L f) ^ 2) := by
  sorry

end OMA.S_mo_484449
